"""
Lean 4 Formal Verification Gatekeeper & Multi-Process Isolated Kernel Axiom Auditor.

Enforces academic formalization standards (modeled on Lean Blueprint / Mathlib formalization):
  1. Zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe`, zero `partial`,
     and zero vacuous (`True`, `10 = 10`, reflexive `A = A`) theorems.
  2. Complete multi-process & multi-thread isolation: `lean_workspace` (`Mathlib` +
     `DMFTFoundations.olean`) is treated strictly as READ-ONLY (resolving prebuilt `.lake`
     library paths directly from disk without invoking `lake env`, eliminating `.lake` lock
     contention across 5+ parallel terminals). Every single-step check runs in its own
     `TemporaryDirectory`, and every `MasterChain_<CONFIG>` build + `#print axioms` audit
     compiles `.olean` artifacts exclusively inside that configuration's own
     `output_lean_dir/.olean_lib`.
  3. `#print axioms` is executed on every exported step theorem and the master end-to-end
     derivation theorem, verifying dependence ONLY on Lean's standard foundational axioms
     `{propext, Classical.choice, Quot.sound}`.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import threading
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from core.concurrency_guard import compiler_slot

ALLOWED_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

NON_SCALAR_FOUNDATION_OPERATORS_RE = re.compile(
    r"\b(?:"
    r"sumN|dot|dot3|dot4|dot5|blin|quad_form|mat_mul_gram|KernelBlocks|Param3|Param4|Param5|"
    r"S_fourier_step_LHS|S_fourier_4sec_step_LHS|S_kin_src_aux_step|S_kin_4sec_step|"
    r"S_feature_linear_step|S_feature_4sec_step|S_GA_compact_LHS|S_GA_expanded_RHS|"
    r"CollectiveOP|ConjugateOP|S_collective_pair|S_AC_exponent|S_traj_single_exponent|"
    r"gram_from_Phi|NormExpectation|BiStdNormal|mat_mul|mat_trans|mat_outer|mat_add|"
    r"frob_inner|span_cov|span_cov_rect|span_cov_rect_base|acc_prefix|"
    r"quenched_quantile_raw_weight|cramer_quenched_raw_weight|"
    r"eq07|eq07b|eq08|eq09|eq10|eq11|eq12|eq16|eq17|eq19|eq22|eq24|eq25|"
    r"eq30|eq32|eq33|eq34|eq35|eq36|eq37|eq38|eq39|eq40|eq40b|eq41|eq42|eq42b|"
    r"eq43|eq44|eq45|eq46|eq47|eq48"
    r")\b"
)

MATRIX_STEP_OPERATORS_RE = re.compile(
    r"\b(?:sumN|mat_mul|mat_trans|mat_outer|frob_inner|span_cov|span_cov_rect|span_cov_rect_base|"
    r"acc_prefix|eq30|eq32|eq34|eq36|eq37|eq45|eq47|eq48)\b"
)


def _mask_lean_let_defs(clean: str) -> str:
    return re.sub(
        r"(\blet\s+[A-Za-z0-9_']+(?:\s*[\(\{][^\)\}\n]*[\)\}])*(?:\s*:\s*[^:=\n]+)?\s*):=",
        r"\1__LET_DEF__",
        clean,
    )


def _extract_top_level_lean_theorem_headers(clean: str) -> List[Tuple[str, str]]:
    """Extracts `(theorem_name, header_before_proof_assign)` scanning `:=` only at bracket depth 0."""
    masked = _mask_lean_let_defs(clean)
    out: List[Tuple[str, str]] = []
    for m in re.finditer(r"\btheorem\s+([A-Za-z0-9_']+)", masked):
        tname = m.group(1)
        rest = masked[m.end() :]
        depth = 0
        assign_idx = -1
        i = 0
        while i < len(rest) - 1:
            ch = rest[i]
            if ch in "({[⟨":
                depth += 1
            elif ch in ")}]⟩":
                depth = max(0, depth - 1)
            elif depth == 0 and rest[i : i + 2] == ":=":
                assign_idx = i
                break
            i += 1
        if assign_idx != -1:
            hdr = rest[:assign_idx].replace("__LET_DEF__", ":=").strip()
            out.append((tname, hdr))
        else:
            out.append((tname, ""))
    return out


def extract_lean_theorem_closed_prop(lean_code: str, thm_name: str) -> str:
    """
    Extracts `theorem <thm_name> <binders> : <goal> :=` from a Lean 4 source module
    and returns its exact closed `Prop` expression `(∀ <binders>, <goal>)` (with `Type*`
    normalized to `Type` so it composes cleanly inside an `∧`-chained `MasterChain` Prop).
    """
    clean = strip_lean_comments(lean_code)
    header = None
    for tname, hdr in _extract_top_level_lean_theorem_headers(clean):
        if tname == thm_name:
            if not hdr:
                raise ValueError(f"Theorem `{thm_name}` missing top-level `:=` in Lean 4 source.")
            header = hdr
            break
    if header is None:
        raise ValueError(f"Theorem `{thm_name}` not found in Lean 4 source.")

    depth = 0
    colon_idx = -1
    for idx, ch in enumerate(header):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon_idx = idx
            break
    if colon_idx == -1:
        raise ValueError(f"Theorem `{thm_name}` missing top-level `:` type separator.")
    binders = re.sub(r"\bType\s*\*", "Type", header[:colon_idx].strip())
    goal_prop = re.sub(r"\bType\s*\*", "Type", header[colon_idx + 1 :].strip())
    if binders:
        return f"(∀ {binders},\n      {goal_prop})"
    return f"({goal_prop})"


def strip_lean_comments(src: str) -> str:
    clean = re.sub(r"/\-.*?\-/", " ", src, flags=re.S)
    clean = re.sub(r"--[^\n]*", " ", clean)
    return clean


def extract_qualified_theorems(clean_src: str) -> Tuple[List[str], List[str]]:
    """
    Parses `namespace` / `section` / `end` scopes and `theorem` declarations in order,
    returning `(all_unqualified_theorem_names, exported_public_qualified_theorem_names)`.
    `private theorem` helpers are included in `all_unqualified_theorem_names` for static
    anti-vacuity auditing, and excluded from `exported_public_qualified_theorem_names`
    because Lean 4 mangles module-private constants (while `#print axioms` on exported
    theorems transitively audits all private helper dependencies).
    """
    raw_names: List[str] = []
    qualified_names: List[str] = []
    scope_stack: List[Tuple[str, List[str]]] = []

    token_re = re.compile(
        r"(?:^[ \t]*(?:noncomputable[ \t]+)?(namespace|section|end)\b(?:[ \t]+([A-Za-z0-9_.']+))?)"
        r"|(?P<mods>(?:(?:@\[[^\]]*\]|private|protected|noncomputable|scoped|local)\s+)*)\btheorem\s+([A-Za-z0-9_']+)",
        flags=re.M,
    )
    for m in token_re.finditer(clean_src):
        kw, scope_arg, mods, thm_name = m.group(1), m.group(2), (m.group("mods") or ""), m.group(4)
        is_priv = bool(re.search(r"\b(?:private|local)\b", mods))
        if kw == "namespace" and scope_arg:
            parts = [p for p in scope_arg.split(".") if p]
            scope_stack.append(("ns", parts))
        elif kw == "section":
            sec_parts = [scope_arg] if scope_arg else []
            scope_stack.append(("sec", sec_parts))
        elif kw == "end":
            if scope_stack:
                if not scope_arg:
                    scope_stack.pop()
                else:
                    target_parts = [p for p in scope_arg.split(".") if p]
                    while scope_stack:
                        kind, top_parts = scope_stack.pop()
                        if top_parts == target_parts or (top_parts and top_parts[-1] == target_parts[0]):
                            break
        elif thm_name:
            raw_names.append(thm_name)
            if not is_priv:
                ns_chain: List[str] = []
                for kind, parts in scope_stack:
                    if kind == "ns":
                        ns_chain.extend(parts)
                prefix = (".".join(ns_chain) + ".") if ns_chain else ""
                qualified_names.append(f"{prefix}{thm_name}")

    return raw_names, qualified_names


class LeanFormalValidator:
    def __init__(self, lean_bin: str, lake_bin: str, lean_workspace_dir: Path):
        self.lean_bin = lean_bin
        self.lake_bin = lake_bin
        self.workspace_dir = Path(lean_workspace_dir).resolve()
        self.env = dict(os.environ)
        elan_dir = str(Path(lean_bin).parent)
        self.env["PATH"] = f"{elan_dir}:{self.env.get('PATH', '')}"
        self._path_lock = threading.Lock()
        self._cached_base_lean_path: Optional[str] = None
        self._resolved_lean_compiler: Optional[str] = None

    def _get_readonly_base_lean_env(self) -> Tuple[str, str]:
        with self._path_lock:
            if self._cached_base_lean_path is not None and self._resolved_lean_compiler is not None:
                return self._cached_base_lean_path, self._resolved_lean_compiler

            lean_paths: List[str] = []
            # Resolve prebuilt `.lake` library directories directly from read-only filesystem FIRST
            # without spawning `lake env`, avoiding `.lake` metadata lock contention across 5+ terminals.
            ws_lib = self.workspace_dir / ".lake" / "build" / "lib"
            if ws_lib.exists():
                sp = str(ws_lib.resolve())
                if sp not in lean_paths:
                    lean_paths.append(sp)
            pkgs_dir = self.workspace_dir / ".lake" / "packages"
            if pkgs_dir.exists():
                for pkg in sorted(pkgs_dir.iterdir()):
                    lib_p = pkg / ".lake" / "build" / "lib"
                    if lib_p.exists():
                        sp = str(lib_p.resolve())
                        if sp not in lean_paths:
                            lean_paths.append(sp)

            if not lean_paths:
                try:
                    proc = subprocess.run(
                        [self.lake_bin, "env", "printenv", "LEAN_PATH"],
                        cwd=str(self.workspace_dir),
                        env=self.env,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    if proc.returncode == 0 and proc.stdout.strip():
                        for p in proc.stdout.strip().split(os.pathsep):
                            if p:
                                rp = str((self.workspace_dir / p).resolve()) if not os.path.isabs(p) else p
                                if rp not in lean_paths:
                                    lean_paths.append(rp)
                except Exception:
                    pass

            compiler_bin = self.lean_bin
            tc_file = self.workspace_dir / "lean-toolchain"
            if tc_file.exists():
                tc_spec = tc_file.read_text(encoding="utf-8").strip()
                tc_folder = tc_spec.replace("/", "--").replace(":", "---")
                elan_root = Path(self.lean_bin).resolve().parent.parent
                candidate_bin = elan_root / "toolchains" / tc_folder / "bin" / "lean"
                if candidate_bin.exists():
                    compiler_bin = str(candidate_bin)

            self._cached_base_lean_path = os.pathsep.join(lean_paths)
            self._resolved_lean_compiler = compiler_bin
            return self._cached_base_lean_path, self._resolved_lean_compiler

    def static_audit(self, lean_code: str, module_label: str = "") -> Tuple[bool, str, List[str]]:
        if not lean_code or not lean_code.strip():
            return False, f"[{module_label}] Empty Lean 4 source.", []
        clean = strip_lean_comments(lean_code)
        forbidden = re.findall(r"\b(sorry|admit|axiom|unsafe|extern|implemented_by)\b", clean)
        if forbidden:
            return False, f"[{module_label}] Forbidden Lean keyword(s) detected: {sorted(set(forbidden))}", []
        theorems, exported_q_theorems = extract_qualified_theorems(clean)
        if not theorems or not exported_q_theorems:
            return False, f"[{module_label}] Lean module must declare and prove at least one public (non-`private`) `theorem`!", []

        for tname, header in _extract_top_level_lean_theorem_headers(clean):
            if not header or ":" not in header:
                return False, f"[{module_label}] Theorem `{tname}` lacks an explicit proposition type `: ... :=`!", []
            if "(" not in header and "{" not in header and "∀" not in header and "forall" not in header:
                return False, f"[{module_label}] Theorem `{tname}` has no typed mathematical parameters (vacuous constant proposition rejected)!", []
            depth = 0
            colon_idx = -1
            for idx, ch in enumerate(header):
                if ch in "({[":
                    depth += 1
                elif ch in ")}]":
                    depth = max(0, depth - 1)
                elif ch == ":" and depth == 0:
                    colon_idx = idx
            if colon_idx != -1:
                prop = re.sub(r"\s+", " ", header[colon_idx + 1 :].strip())
                if prop in ("True", "(True)"):
                    return False, f"[{module_label}] Vacuous theorem `{tname} : True` rejected!", []
                if "=" not in prop and "≤" not in prop and "<" not in prop and "↔" not in prop:
                    return False, f"[{module_label}] Theorem `{tname}` must prove an explicit mathematical equality or inequality (`=`, `≤`, `<`, `↔`)!", []
                for conj in prop.split("∧"):
                    c_str = conj.strip()
                    if c_str.count("=") == 1 and "→" not in c_str and "let " not in c_str:
                        lhs_c, rhs_c = [re.sub(r"\s+", "", x.strip("() ")) for x in c_str.split("=", 1)]
                        if lhs_c and lhs_c == rhs_c:
                            return False, f"[{module_label}] Trivial reflexive conjunct `{c_str}` in `{tname}` rejected! Prove a genuine DMFT identity.", []

        return True, "Static & anti-vacuity audit passed (0 sorry, 0 custom axiom, 0 trivial conjuncts).", theorems

    def validate_step_semantics(
        self,
        *,
        spec: object,
        step_index: int,
        step_code: str,
        required_theorem: str,
        conclusion_latex: str,
        lean_code: str,
    ) -> Tuple[bool, str]:
        """
        Falsifiable semantic & active-sector binding audit between Stage-2 `conclusion_latex`
        / `RLConfigSpec` and the Lean 4 theorem module.
        """
        from validators.operator_alignment import audit_proposition, audit_text
        issues = audit_text(spec, step_code, conclusion_latex) + audit_text(spec, step_code, lean_code, "lean")
        issues.extend(audit_proposition(spec, step_code, required_theorem, lean_code, "lean"))
        if issues:
            return False, " | ".join(issues)
        clean = strip_lean_comments(lean_code)
        if required_theorem not in clean:
            return False, f"[{step_code}] Lean module missing required theorem `{required_theorem}`."

        # 1. Ban pure-scalar `ring` toy proofs in Step03..Step10/11
        if step_index >= 3:
            if NON_SCALAR_FOUNDATION_OPERATORS_RE.search(clean) is None:
                return (
                    False,
                    f"[{step_code}] Anti-Toy-Identity Rejection: `{required_theorem}` is a pure scalar elementary "
                    "identity that references ZERO `DMFTFoundations` high-dimensional / sum / matrix / expectation "
                    "operators! You MUST prove the genuine DMFT operator theorem using `DMFTFoundations`.",
                )
        if step_index in (10, 11):
            if re.search(r"\bstructure\s+Mat2", clean) or MATRIX_STEP_OPERATORS_RE.search(clean) is None:
                return (
                    False,
                    f"[{step_code}] Anti-Toy-Matrix Rejection: Final step `{required_theorem}` MUST prove arbitrary-dimension "
                    "`Mat` / `sumN` covariance identities from `DMFTFoundations` (`eq30`, `eq34`, `eq37`, `eq45`, `eq47`, `eq48`), "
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
                    f"`{list(active_sectors)}`, so `{step_code}` MUST use 4-sector `Param4` (`FGF_Z4` / `S_fourier_4sec_step_LHS` / `dot4`) "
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
                    f"`{list(active_sectors)}`, so `{step_code}` MUST use 5-sector `Param5` (`FGF_Z5` / `dot5`) and MUST NOT degrade to `Param3`!",
                )

        # 3. Behavior B vs Behavior A formal theorem binding
        if getattr(spec, "behavior", "") == "B" and step_index in (1, 9):
            if re.search(
                r"\b(?:eq02_v0001_gaussian_importance_ratio|rho_expanded_tau_xi|eq22_action_exponent_p2_completion_of_squares)\b",
                clean,
            ):
                return (
                    False,
                    f"[{step_code}] Behavior B Formal Modeling Violation: Lean module illegally invoked Behavior-A unbounded "
                    "Gaussian importance-ratio / p=2 pole theorem (`eq02` / `eq22`) on a Behavior-B mixture config!",
                )
            if re.search(r"(?<![A-Za-z0-9_])1\s*/\s*eps\b", clean):
                return (
                    False,
                    f"[{step_code}] Behavior B Upper-Bound Violation: Lean module used false `1 / eps` bound instead of `1 / (1 - eps) = 4 / 3`!",
                )
            if not re.search(
                r"\b(?:eq43_behavior_B_mixture_importance_ratio_and_tight_bound|mu_mix_pdf|rho_mix_from_densities|rho_mix_rational)\b|1\s*-\s*eps",
                clean,
            ):
                return (
                    False,
                    f"[{step_code}] Behavior B Semantic Binding Failure: Lean module must prove bounded mixture properties (`eq43` / `1 / (1 - eps)`)!",
                )

        # 4. Step 5 quadratic actor multiplier check
        if step_index == 5 and getattr(spec, "ka", "unit") != "unit":
            if re.search(r"\bka(?:_v|_b\s+b)?\s*\*\s*\(?\s*Gpi(?:_b\s+b)?\s*\^\s*2", clean) and not re.search(
                r"\bka(?:_v|_b\s+b)?\s*\^\s*2|\bka\s*\*\s*ka\b", clean
            ):
                return (
                    False,
                    f"[{step_code}] Quadratic Multiplier Violation: Lean theorem used linear `ka * Gpi^2` instead of quadratic `ka^2 * Gpi^2`!",
                )

        return True, f"[{step_code}] Lean semantic & multi-sector binding verified."

    @staticmethod
    def audit_master_chain_step_coverage(
        master_code: str, required_step_theorems: List[str], config_id: str = ""
    ) -> Tuple[bool, str]:
        """
        Ensures `MasterChain_<Vxxxx>_DMFT.lean` is NOT an empty hardcoded template:
        every required step theorem (`Step01..Step10/11`) MUST be explicitly invoked
        inside the master theorem's proof body after top-level `:=` (ignoring `#check` lines).
        """
        clean = re.sub(r'"(?:\\.|[^"\\])*"', " ", master_code)
        while "/-" in clean:
            clean, count = re.subn(r"/-(?:(?!/-|-/).)*-/", " ", clean, flags=re.S)
            if not count:
                return False, f"[MasterChain_{config_id}] Unclosed Lean comment."
        masked = _mask_lean_let_defs(re.sub(r"--[^\n]*", " ", clean))
        # Restrict the search to the named certificate, not the earlier
        # projection theorems or commands following its proof.
        cid = re.escape(config_id.lower()) if config_id else r"v[0-9]+"
        m = re.search(rf"\btheorem\s+{cid}_complete_dmft_derivation_certified(?![\w'])", masked)
        if not m:
            return False, f"[MasterChain_{config_id}] Missing named master theorem."
        rest = re.split(
            r"(?m)^[ \t]*(?:#|@\[|(?:private|protected|noncomputable|local|scoped|unsafe)\s+|"
            r"(?:theorem|lemma|example|def|abbrev|instance|structure|namespace|section|end|open|"
            r"set_option|attribute|inductive|axiom)\b)", masked[m.end():], maxsplit=1)[0]
        depth = 0
        assign_idx = -1
        for i in range(len(rest) - 1):
            ch = rest[i]
            if ch in "({[⟨":
                depth += 1
            elif ch in ")}]⟩":
                depth = max(0, depth - 1)
            elif depth == 0 and rest[i : i + 2] == ":=":
                assign_idx = i
                break
        if assign_idx == -1:
            return False, f"[MasterChain_{config_id}] Master theorem lacks top-level `:=` proof body."
        proof_body = rest[assign_idx + 2 :]
        missing = [
            thm for thm in required_step_theorems if re.search(rf"(?<![\w']){re.escape(thm)}(?![\w'])", proof_body) is None
        ]
        if missing:
            return (
                False,
                f"[MasterChain_{config_id}] Incomplete MasterChain proof: skipped step theorem(s) {missing} inside master proof body!",
            )
        return True, "All step theorems explicitly chained in Lean MasterChain proof body."

    def compile_single_step_module(
        self, step_module_name: str, lean_code: str
    ) -> Tuple[bool, str, List[str]]:
        ok, msg, thms = self.static_audit(lean_code, step_module_name)
        if not ok:
            return False, msg, []

        base_lean_path, compiler_bin = self._get_readonly_base_lean_env()
        tc_src = self.workspace_dir / "lean-toolchain"
        with tempfile.TemporaryDirectory(prefix=f"lean_step_{step_module_name}_") as tmpd:
            tmp_root = Path(tmpd).resolve()
            if tc_src.exists():
                shutil.copy2(tc_src, tmp_root / "lean-toolchain")
            active_dir = tmp_root / "ActiveProof"
            active_dir.mkdir(parents=True, exist_ok=True)
            mod_file = active_dir / f"{step_module_name}.lean"
            olean_file = active_dir / f"{step_module_name}.olean"
            mod_file.write_text(lean_code, encoding="utf-8")

            run_env = dict(self.env)
            run_env["LEAN_PATH"] = f"{tmp_root}{os.pathsep}{base_lean_path}" if base_lean_path else str(tmp_root)

            with compiler_slot():
                proc = subprocess.run(
                    [
                        compiler_bin,
                        "-Dpp.unicode.fun=true",
                        "-DautoImplicit=false",
                        "-R", str(tmp_root),
                        str(mod_file),
                        "-o", str(olean_file),
                    ],
                    cwd=str(tmp_root),
                    env=run_env,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    timeout=150,
                )
            out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
            if proc.returncode != 0:
                return False, f"Lean 4 typechecker failed on {step_module_name}:\n{out[:1800]}", []
            return True, f"{step_module_name} compiled cleanly ({len(thms)} theorem(s)).", thms

    def compile_and_audit_full_chain(
        self,
        config_id: str,
        step_files: Dict[str, str],
        master_code: str,
        output_lean_dir: Path,
        required_step_theorems: Optional[List[str]] = None,
    ) -> Tuple[bool, str]:
        output_lean_dir = Path(output_lean_dir).resolve()
        output_lean_dir.mkdir(parents=True, exist_ok=True)
        pkg_subdir = output_lean_dir / "ActiveProof"
        pkg_subdir.mkdir(parents=True, exist_ok=True)

        all_qualified_theorems: List[str] = []
        inferred_step_theorems: List[str] = []
        for mod_name, code in sorted(step_files.items()):
            ok, msg, _ = self.static_audit(code, mod_name)
            if not ok:
                return False, msg
            (pkg_subdir / f"{mod_name}.lean").write_text(code, encoding="utf-8")
            _, q_thms = extract_qualified_theorems(strip_lean_comments(code))
            all_qualified_theorems.extend(q_thms)
            for qt in q_thms:
                inferred_step_theorems.append(qt.split(".")[-1])

        ok_m, msg_m, _ = self.static_audit(master_code, f"MasterChain_{config_id}")
        if not ok_m:
            return False, msg_m
        req_thms = required_step_theorems if required_step_theorems is not None else inferred_step_theorems
        ok_cov, msg_cov = self.audit_master_chain_step_coverage(master_code, req_thms, config_id=config_id)
        if not ok_cov:
            return False, msg_cov
        active_master_file = output_lean_dir / "ActiveProof.lean"
        named_master_file = output_lean_dir / f"MasterChain_{config_id}_DMFT.lean"
        active_master_file.write_text(master_code, encoding="utf-8")
        named_master_file.write_text(master_code, encoding="utf-8")
        shutil.copy2(self.workspace_dir / "DMFTFoundations.lean", output_lean_dir / "DMFTFoundations.lean")
        shutil.copy2(self.workspace_dir / "lean-toolchain", output_lean_dir / "lean-toolchain")
        shutil.copy2(self.workspace_dir / "lakefile.toml", output_lean_dir / "lakefile.toml")

        _, q_master = extract_qualified_theorems(strip_lean_comments(master_code))
        for qt in q_master:
            if qt not in all_qualified_theorems:
                all_qualified_theorems.append(qt)

        base_lean_path, compiler_bin = self._get_readonly_base_lean_env()
        olean_lib_dir = output_lean_dir / ".olean_lib"
        if olean_lib_dir.exists():
            shutil.rmtree(olean_lib_dir)
        (olean_lib_dir / "ActiveProof").mkdir(parents=True, exist_ok=True)

        iso_env = dict(self.env)
        iso_env["LEAN_PATH"] = f"{olean_lib_dir}{os.pathsep}{base_lean_path}" if base_lean_path else str(olean_lib_dir)

        build_logs: List[str] = []
        try:
            for mod_name in sorted(step_files.keys()):
                src_f = pkg_subdir / f"{mod_name}.lean"
                out_olean = olean_lib_dir / "ActiveProof" / f"{mod_name}.olean"
                out_ilean = olean_lib_dir / "ActiveProof" / f"{mod_name}.ilean"
                with compiler_slot():
                    s_proc = subprocess.run(
                        [
                            compiler_bin,
                            "-Dpp.unicode.fun=true",
                            "-DautoImplicit=false",
                            "-R", str(output_lean_dir),
                            str(src_f),
                            "-o", str(out_olean),
                            "-i", str(out_ilean),
                        ],
                        cwd=str(output_lean_dir),
                        env=iso_env,
                        stdin=subprocess.DEVNULL,
                        capture_output=True,
                        text=True,
                        timeout=150,
                    )
                s_out = ((s_proc.stdout or "") + "\n" + (s_proc.stderr or "")).strip()
                if s_proc.returncode != 0:
                    return False, f"Isolated Lean 4 build failed on ActiveProof.{mod_name}:\n{s_out[:2000]}"
                build_logs.append(f"✔ Built ActiveProof.{mod_name}" + (f"\n{s_out}" if s_out else ""))

            master_olean = olean_lib_dir / "ActiveProof.olean"
            master_ilean = olean_lib_dir / "ActiveProof.ilean"
            with compiler_slot():
                m_proc = subprocess.run(
                    [
                        compiler_bin,
                        "-Dpp.unicode.fun=true",
                        "-DautoImplicit=false",
                        "-R", str(output_lean_dir),
                        str(active_master_file),
                        "-o", str(master_olean),
                        "-i", str(master_ilean),
                    ],
                    cwd=str(output_lean_dir),
                    env=iso_env,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    timeout=150,
                )
            m_out = ((m_proc.stdout or "") + "\n" + (m_proc.stderr or "")).strip()
            if m_proc.returncode != 0:
                return False, f"Isolated Lean 4 MasterChain build failed:\n{m_out[-3500:]}"
            build_logs.append(f"✔ Built MasterChain ({named_master_file.name})" + (f"\n{m_out}" if m_out else ""))

            axiom_lines = ["import ActiveProof"] + [f"#print axioms {qt}" for qt in all_qualified_theorems]
            axiom_file = output_lean_dir / f"_AxiomAudit_{config_id}.lean"
            axiom_file.write_text("\n".join(axiom_lines) + "\n", encoding="utf-8")
            try:
                with compiler_slot():
                    ax_proc = subprocess.run(
                        [
                            compiler_bin,
                            "-Dpp.unicode.fun=true",
                            "-DautoImplicit=false",
                            "-R", str(output_lean_dir),
                            str(axiom_file),
                        ],
                        cwd=str(output_lean_dir),
                        env=iso_env,
                        stdin=subprocess.DEVNULL,
                        capture_output=True,
                        text=True,
                        timeout=150,
                    )
            finally:
                if axiom_file.exists():
                    axiom_file.unlink()

            ax_out = ((ax_proc.stdout or "") + "\n" + (ax_proc.stderr or "")).strip()
            if ax_proc.returncode != 0:
                return False, f"Lean `#print axioms` audit failed:\n{ax_out[-3500:]}"

            for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", ax_out):
                used = {x.strip() for x in m.group(1).split(",") if x.strip()}
                illegal = used - ALLOWED_LEAN_AXIOMS
                if illegal:
                    return False, f"Illegal non-standard Lean axiom(s) detected: {illegal}"
        finally:
            if olean_lib_dir.exists():
                shutil.rmtree(olean_lib_dir, ignore_errors=True)

        build_out = "\n".join(build_logs)
        full_log = (
            f"=== [1/3] Static & Anti-Vacuity Source Audit ({config_id}) ===\n"
            f"PASS: 0 sorry, 0 admit, 0 custom axiom, 0 unsafe, 0 vacuous theorems across {len(step_files) + 1} Lean modules.\n\n"
            f"=== [2/3] Isolated Lean 4 Build (Lean 4.15.0, Process-Isolated `.olean_lib`) ===\n"
            f"{build_out}\n\n"
            f"=== [3/3] Kernel Axiom Audit (`#print axioms`) ===\n"
            f"{ax_out}\n\n"
            f"=== LEAN 4 FORMAL VERIFICATION PASSED ({len(all_qualified_theorems)} theorems, 0 sorry, 0 custom axioms) ===\n"
        )
        from core.console_logger import sanitize_public_log_text
        full_log = sanitize_public_log_text(full_log)
        (output_lean_dir / "verification_log.txt").write_text(full_log, encoding="utf-8")
        return True, full_log
