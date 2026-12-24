"""
Coq 8.20 Formal Verification Gatekeeper & Independent Kernel Checker (`coqchk -silent -o`).

Enforces strict step-by-step equation (`LHS = RHS`) formal verification:
  1. Zero `Admitted`, zero `admit`, zero custom `Axiom`, `Parameter`, `Hypothesis`, `Conjecture`.
  2. Every individual step file `Step01.v`..`Step10/11.v` and `MasterChain_<CONFIG>_DMFT.v`
     must compile cleanly with `coqc` (Coq 8.20.1).
  3. Every compiled `.vo` module is independently re-verified by Coq's standalone kernel
     checker `coqchk -silent -o`.
"""
from __future__ import annotations

import re
import subprocess
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from core.concurrency_guard import compiler_slot

NON_SCALAR_COQ_FOUNDATION_OPERATORS_RE = re.compile(
    r"\b(?:"
    r"sumN|dot|dot3|dot4|dot5|blin|quad_form|mat_mul_gram|KernelBlocks|Param3|Param4|Param5|"
    r"S_fourier_step_LHS|S_fourier_4sec_step_LHS|S_kin_src_aux_step|S_kin_4sec_step|"
    r"S_feature_linear_step|S_feature_4sec_step|S_GA_compact_LHS|S_GA_expanded_RHS|"
    r"CollectiveOP|ConjugateOP|S_collective_pair|S_AC_exponent|S_traj_single_exponent|"
    r"gram_from_Phi|NormExpectation|BiStdNormal|mat_mul|mat_trans|mat_outer|mat_add|"
    r"frob_inner|span_cov|span_cov_rect|span_cov_rect_base|acc_prefix|"
    r"quenched_quantile_raw_weight|"
    r"eq07|eq07b|eq08|eq09|eq10|eq11|eq12|eq16|eq17|eq19|eq22|eq24|eq25|"
    r"eq30|eq32|eq33|eq34|eq35|eq36|eq37|eq38|eq39|eq40|eq40b|eq41|eq42|eq42b|"
    r"eq43|eq44|eq45|eq46|eq47|eq48|v0032_eq"
    r")\b"
)

COQ_MATRIX_STEP_OPERATORS_RE = re.compile(
    r"\b(?:sumN|mat_mul|mat_trans|mat_outer|frob_inner|span_cov|span_cov_rect|span_cov_rect_base|"
    r"acc_prefix|eq30|eq32|eq34|eq36|eq37|eq45|eq47|eq48|v0032_eq30|v0032_eq32)\b"
)


def strip_coq_comments(src: str) -> str:
    prev = None
    out = src
    while prev != out:
        prev = out
        out = re.sub(r"\(\*[^()*]*\*\)", " ", out)
    return out


def extract_coq_theorem_closed_prop(coq_code: str, thm_name: str) -> str:
    """
    Extracts `Theorem <thm_name> <binders> : <stmt>. Proof.` from a Coq `.v` module
    and returns its exact closed `Prop` `(forall <binders>, <stmt>)` (or `(<stmt>)`
    when `<binders>` is empty).
    """
    clean = strip_coq_comments(coq_code)
    m = re.search(
        rf"\b(?:Theorem|Lemma)\s+{re.escape(thm_name)}\b([\s\S]*?)\.\s*Proof\b",
        clean,
    )
    if not m:
        raise ValueError(f"Theorem `{thm_name}` not found in Coq source.")
    header = m.group(1).strip()
    depth = 0
    colon_idx = -1
    i = 0
    while i < len(header):
        ch = header[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if i + 1 < len(header) and header[i + 1] == "=":
                i += 2
                continue
            colon_idx = i
            break
        i += 1
    if colon_idx == -1:
        raise ValueError(f"Coq Theorem `{thm_name}` missing top-level `:` separator.")
    binders = header[:colon_idx].strip()
    goal_prop = header[colon_idx + 1 :].strip()
    if binders:
        return f"(forall {binders},\n    {goal_prop})"
    return f"({goal_prop})"


class CoqFormalValidator:
    def __init__(self, coqc_bin: str, coqchk_bin: str, coq_foundations_dir: Path):
        self.coqc_bin = coqc_bin
        self.coqchk_bin = coqchk_bin
        self.foundations_dir = Path(coq_foundations_dir)
        self.v0001_base = self.foundations_dir / "V0001DMFT"
        self.v0032_base = self.foundations_dir / "V0032Base"

    def static_audit(self, coq_code: str, module_label: str = "") -> Tuple[bool, str, List[str]]:
        if not coq_code or not coq_code.strip():
            return False, f"[{module_label}] Empty Coq source.", []
        clean = strip_coq_comments(coq_code)
        forbidden = re.findall(
            r"\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Hypothesis|Hypotheses|Conjecture)\b",
            clean,
        )
        if forbidden:
            return False, f"[{module_label}] Forbidden Coq keyword(s) detected: {sorted(set(forbidden))}", []
        theorems = re.findall(r"\b(?:Theorem|Lemma)\s+([A-Za-z0-9_']+)\b", clean)
        if not theorems:
            return False, f"[{module_label}] Coq module must declare and prove at least one `Theorem` or `Lemma`!", []
        if "Qed." not in clean:
            return False, f"[{module_label}] Coq proof must terminate with `Qed.`!", []

        # Anti-vacuity theorem audit: reject `True`, `10 = 10`, or unquantified constant theorems
        for m_thm in re.finditer(r"\b(?:Theorem|Lemma)\s+([A-Za-z0-9_']+)\s*:([\s\S]*?)\.\s*Proof\b", clean):
            tname = m_thm.group(1)
            stmt = re.sub(r"\s+", " ", m_thm.group(2).strip())
            if "forall" not in stmt and "(" not in stmt:
                return False, f"[{module_label}] Coq Theorem `{tname}` lacks universally quantified mathematical parameters (`forall ...`)!", []
            if stmt in ("True", "(True)") or stmt.endswith("-> True"):
                return False, f"[{module_label}] Vacuous Coq Theorem `{tname} : True` rejected!", []
            if "=" not in stmt and "<=" not in stmt and "<" not in stmt and "<->" not in stmt:
                return False, f"[{module_label}] Coq Theorem `{tname}` must prove an explicit equality or inequality (`=`, `<=`, `<`, `<->`)!", []
            tail = stmt.split(",")[-1] if "forall" in stmt and "," in stmt else stmt
            tail_concl = tail.split("->")[-1].strip()
            for conj in tail_concl.split("/\\"):
                c_str = conj.strip()
                if c_str.count("=") == 1 and "let " not in c_str:
                    lhs_c, rhs_c = [re.sub(r"\s+", "", x.strip("() ")) for x in c_str.split("=", 1)]
                    if lhs_c and lhs_c == rhs_c:
                        return False, f"[{module_label}] Trivial reflexive conjunct `{c_str}` in Coq Theorem `{tname}` rejected!", []

        return True, "Static & anti-vacuity audit passed (0 Admitted, 0 custom Axiom, 0 trivial conjuncts).", theorems

    def validate_step_semantics(
        self,
        *,
        spec: object,
        step_index: int,
        step_code: str,
        required_theorem: str,
        conclusion_latex: str,
        coq_code: str,
    ) -> Tuple[bool, str]:
        """
        Falsifiable semantic & active-sector binding audit between Stage-2 `conclusion_latex`
        / `RLConfigSpec` and the Coq 8.20 `.v` theorem module.
        """
        from validators.operator_alignment import audit_proposition, audit_text
        issues = audit_text(spec, step_code, conclusion_latex) + audit_text(spec, step_code, coq_code, "coq")
        issues.extend(audit_proposition(spec, step_code, required_theorem, coq_code, "coq"))
        if issues:
            return False, " | ".join(issues)
        clean = strip_coq_comments(coq_code)
        if required_theorem not in clean:
            return False, f"[{step_code}] Coq module missing required theorem `{required_theorem}`."

        # 1. Ban pure-scalar `ring` toy identities in Step03..Step10/11
        if step_index >= 3:
            if NON_SCALAR_COQ_FOUNDATION_OPERATORS_RE.search(clean) is None:
                return (
                    False,
                    f"[{step_code}] Anti-Toy-Identity Rejection: Coq Theorem `{required_theorem}` is a pure scalar "
                    "`ring` toy identity that references ZERO `V0001DMFT` / `V0032DMFT` high-dimensional / sum / "
                    "matrix / expectation operators! Prove the genuine DMFT step identity over foundation operators.",
                )
        if step_index in (10, 11):
            if re.search(r"\bRecord\s+Mat2", clean) or COQ_MATRIX_STEP_OPERATORS_RE.search(clean) is None:
                return (
                    False,
                    f"[{step_code}] Anti-Toy-Matrix Rejection: Final step Coq Theorem `{required_theorem}` MUST prove "
                    "arbitrary-dimension `Mat` / `sumN` covariance identities (`eq30`, `eq32`, `eq34`, `eq37`, `eq45`, `eq47`, `eq48`), "
                    "NOT a 2x2 scalar toy matrix!",
                )

        # 2. Multi-sector dimensionality binding (ban Param3 degradation on 4/5-sector configs)
        active_sectors = getattr(spec, "active_sectors", ("w", "theta_pi", "theta_mu"))
        is_gaussian = getattr(spec, "dmft_route", "GAUSSIAN_10_STEP") == "GAUSSIAN_10_STEP"
        n_sec = len(active_sectors)
        sec4_steps = (1, 3, 8) if is_gaussian else (1, 3)
        sec5_steps = (1, 8) if is_gaussian else (1,)
        if n_sec == 4 and step_index in sec4_steps:
            has_4sec = bool(
                re.search(
                    r"\b(?:Param4|FGF_Z4|zero_sources4|eq40_fgf4_zero_source_normalization|"
                    r"S_fourier_4sec_step_LHS|eq41_multi_iteration_fourier_4sec_split|"
                    r"dot4|eq42_post_hst_4sec_phase_grouping)\b",
                    clean,
                )
            )
            if not has_4sec:
                return (
                    False,
                    f"[{step_code}] Multi-Sector Dimensionality Violation: `{getattr(spec, 'config_id', '')}` has 4 active sectors "
                    f"`{list(active_sectors)}`, so Coq `{step_code}` MUST use 4-sector `Param4` (`FGF_Z4` / `S_fourier_4sec_step_LHS` / `dot4`) "
                    "and MUST NOT degrade to 3-sector `Param3`!",
                )
        elif n_sec == 5 and step_index in sec5_steps:
            has_5sec = bool(
                re.search(
                    r"\b(?:Param5|FGF_Z5|zero_sources5|eq40b_fgf5_zero_source_normalization|"
                    r"dot5|eq42b_post_hst_5sec_phase_grouping)\b",
                    clean,
                )
            )
            if not has_5sec:
                return (
                    False,
                    f"[{step_code}] Multi-Sector Dimensionality Violation: `{getattr(spec, 'config_id', '')}` has 5 active sectors "
                    f"`{list(active_sectors)}`, so Coq `{step_code}` MUST use 5-sector `Param5` (`FGF_Z5` / `dot5`) and MUST NOT degrade to `Param3`!",
                )

        # 3. Behavior B vs Behavior A formal theorem binding
        if getattr(spec, "behavior", "") == "B" and step_index in (1, 9):
            if re.search(
                r"\b(?:eq02_v0001_gaussian_importance_ratio|rho_expanded_tau_xi|eq22_action_exponent_p2_completion_of_squares)\b",
                clean,
            ):
                return (
                    False,
                    f"[{step_code}] Behavior B Formal Modeling Violation: Coq module illegally invoked Behavior-A unbounded "
                    "Gaussian importance-ratio / p=2 pole theorem (`eq02` / `eq22`) on a Behavior-B mixture config!",
                )
            if re.search(r"(?<![A-Za-z0-9_])1\s*/\s*eps\b", clean):
                return (
                    False,
                    f"[{step_code}] Behavior B Upper-Bound Violation: Coq module used false `1 / eps` bound instead of `1 / (1 - eps) = 4 / 3`!",
                )
            if not re.search(
                r"\b(?:eq43_behavior_B_mixture_importance_ratio_and_tight_bound|mu_mix_pdf|rho_mix_from_densities|rho_mix_rational)\b|1\s*-\s*eps",
                clean,
            ):
                return (
                    False,
                    f"[{step_code}] Behavior B Semantic Binding Failure: Coq module must prove bounded mixture properties (`eq43` / `1 / (1 - eps)`)!",
                )

        # 4. Step 5 quadratic actor multiplier check
        if step_index == 5 and getattr(spec, "ka", "unit") != "unit":
            if re.search(r"\bka(?:_v|_b\s+b)?\s*\*\s*\(?\s*Gpi(?:_b\s+b)?\s*\^\s*2", clean) and not re.search(
                r"\bka(?:_v|_b\s+b)?\s*\^\s*2|\bka\s*\*\s*ka\b", clean
            ):
                return (
                    False,
                    f"[{step_code}] Quadratic Multiplier Violation: Coq theorem used linear `ka * Gpi^2` instead of quadratic `ka^2 * Gpi^2`!",
                )

        return True, f"[{step_code}] Coq semantic & multi-sector binding verified."

    @staticmethod
    def audit_master_chain_step_coverage(
        master_code: str, required_step_theorems: List[str], config_id: str = ""
    ) -> Tuple[bool, str]:
        """
        Ensures `MasterChain_<Vxxxx>_DMFT.v` genuinely chains every step theorem (`Step01..Step10/11`)
        inside `Proof. ... Qed.` (not merely `Require Import` or `Check`!).
        """
        clean = re.sub(r'"(?:[^"]|"")*"', " ", master_code)
        while "(*" in clean:
            clean, count = re.subn(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", " ", clean, flags=re.S)
            if not count:
                return False, f"[MasterChain_{config_id}] Unclosed Coq comment."
        # The projection lemmas precede the certificate. A reference inside a
        # helper, a Check, or the certificate statement is not a proof use.
        cid = re.escape(config_id.lower()) if config_id else r"v[0-9]+"
        master = re.search(rf"\bTheorem\s+{cid}_complete_dmft_derivation_certified(?![\w'])", clean)
        if not master:
            return False, f"[MasterChain_{config_id}] Missing named master theorem."
        block = re.split(r"\b(?:Theorem|Lemma|Fact|Corollary|Proposition|Definition|Remark)\s+",
                         clean[master.end():], maxsplit=1)[0]
        m = re.search(r"\.\s*Proof\b([\s\S]*?)\bQed\s*\.", block)
        if not m or re.search(r"\b(?:Abort|Defined|Admitted)\s*\.", m.group(1)):
            return False, f"[MasterChain_{config_id}] Missing `Proof. ... Qed.` block in Coq MasterChain."
        proof_body = m.group(1)
        missing = [
            thm for thm in required_step_theorems if re.search(rf"(?<![\w']){re.escape(thm)}(?![\w'])", proof_body) is None
        ]
        if missing:
            return (
                False,
                f"[MasterChain_{config_id}] Incomplete Coq MasterChain proof: skipped step theorem(s) {missing} inside `Proof. ... Qed.`!",
            )
        return True, "All step theorems explicitly chained in Coq MasterChain proof term."

    def compile_single_step_module(
        self, step_module_name: str, coq_code: str, ns_name: str = "ConfigDMFT"
    ) -> Tuple[bool, str, List[str]]:
        ok, msg, thms = self.static_audit(coq_code, step_module_name)
        if not ok:
            return False, msg, []

        with tempfile.TemporaryDirectory(prefix="coq_step_") as tmpd:
            tmp_path = Path(tmpd)
            v_file = tmp_path / f"{step_module_name}.v"
            v_file.write_text(coq_code, encoding="utf-8")
            cmd = [
                self.coqc_bin,
                "-Q", str(self.v0001_base), "V0001DMFT",
                "-Q", str(self.v0032_base), "V0032DMFT",
                "-Q", str(tmp_path), ns_name,
                str(v_file),
            ]
            with compiler_slot():
                proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
            out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
            if proc.returncode != 0:
                return False, f"coqc failed on {step_module_name}.v:\n{out[:1800]}", []
            return True, f"{step_module_name}.v compiled cleanly ({len(thms)} theorem(s)).", thms

    def compile_and_audit_full_chain(
        self,
        config_id: str,
        step_files: Dict[str, str],
        master_code: str,
        output_coq_dir: Path,
        required_step_theorems: Optional[List[str]] = None,
    ) -> Tuple[bool, str]:
        output_coq_dir.mkdir(parents=True, exist_ok=True)
        ns_name = f"{config_id}Cert"

        ordered_modules: List[str] = []
        compile_logs: List[str] = []
        inferred_step_theorems: List[str] = []

        for mod_name in sorted(step_files.keys()):
            code = step_files[mod_name]
            ok, msg, thms_mod = self.static_audit(code, mod_name)
            if not ok:
                return False, msg
            if thms_mod:
                inferred_step_theorems.append(thms_mod[-1])
            v_path = output_coq_dir / f"{mod_name}.v"
            v_path.write_text(code, encoding="utf-8")
            ordered_modules.append(mod_name)

        master_mod = f"MasterChain_{config_id}_DMFT"
        ok_m, msg_m, _ = self.static_audit(master_code, master_mod)
        if not ok_m:
            return False, msg_m
        req_thms = required_step_theorems if required_step_theorems is not None else inferred_step_theorems
        ok_cov, msg_cov = self.audit_master_chain_step_coverage(master_code, req_thms, config_id=config_id)
        if not ok_cov:
            return False, msg_cov
        (output_coq_dir / f"{master_mod}.v").write_text(master_code, encoding="utf-8")
        ordered_modules.append(master_mod)

        for mod_name in ordered_modules:
            v_path = output_coq_dir / f"{mod_name}.v"
            cmd = [
                self.coqc_bin,
                "-Q", str(self.v0001_base), "V0001DMFT",
                "-Q", str(self.v0032_base), "V0032DMFT",
                "-Q", str(output_coq_dir), ns_name,
                str(v_path),
            ]
            with compiler_slot():
                proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
            out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
            if proc.returncode != 0:
                return False, f"coqc failed on {mod_name}.v:\n{out[:1800]}"
            compile_logs.append(f"[coqc] Compiled {mod_name}.v\n{out}".strip())

        chk_targets = [f"{ns_name}.{m}" for m in ordered_modules]
        chk_cmd = [
            self.coqchk_bin,
            "-R", str(self.v0001_base), "V0001DMFT",
            "-R", str(self.v0032_base), "V0032DMFT",
            "-R", str(output_coq_dir), ns_name,
            "-silent", "-o",
            *chk_targets,
        ]
        with compiler_slot():
            chk_proc = subprocess.run(chk_cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
        chk_out = ((chk_proc.stdout or "") + "\n" + (chk_proc.stderr or "")).strip()
        if chk_proc.returncode != 0:
            return False, f"coqchk failed:\n{chk_out[:1800]}"

        ver_proc = subprocess.run([self.coqc_bin, "--version"], stdin=subprocess.DEVNULL, capture_output=True, text=True)
        full_log = (
            f"=== [1/3] Coq Compiler Version ===\n{ver_proc.stdout.strip()}\n\n"
            f"=== [2/3] Static Audit & Step-by-Step Compilation ({config_id}) ===\n"
            f"PASS: 0 Admitted, 0 admit, 0 custom Axiom/Parameter across {len(ordered_modules)} Coq modules.\n"
            + "\n".join(compile_logs)
            + f"\n\n=== [3/3] Independent Kernel Verification (`coqchk -silent -o`) ===\n{chk_out}\n\n"
            f"=== COQ 8.20 FORMAL VERIFICATION PASSED (0 Admitted, All Equalities Certified) ===\n"
        )
        from core.console_logger import sanitize_public_log_text
        full_log = sanitize_public_log_text(full_log)
        (output_coq_dir / "verification_log.txt").write_text(full_log, encoding="utf-8")
        return True, full_log
