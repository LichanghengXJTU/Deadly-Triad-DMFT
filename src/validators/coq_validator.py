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
from typing import Dict, List, Tuple

from core.concurrency_guard import local_cpu_slot


def strip_coq_comments(src: str) -> str:
    prev = None
    out = src
    while prev != out:
        prev = out
        out = re.sub(r"\(\*[^()*]*\*\)", " ", out)
    return out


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
            with local_cpu_slot():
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
    ) -> Tuple[bool, str]:
        output_coq_dir.mkdir(parents=True, exist_ok=True)
        ns_name = f"{config_id}Cert"

        ordered_modules: List[str] = []
        compile_logs: List[str] = []

        for mod_name in sorted(step_files.keys()):
            code = step_files[mod_name]
            ok, msg, _ = self.static_audit(code, mod_name)
            if not ok:
                return False, msg
            v_path = output_coq_dir / f"{mod_name}.v"
            v_path.write_text(code, encoding="utf-8")
            ordered_modules.append(mod_name)

        master_mod = f"MasterChain_{config_id}_DMFT"
        ok_m, msg_m, _ = self.static_audit(master_code, master_mod)
        if not ok_m:
            return False, msg_m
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
            with local_cpu_slot():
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
        with local_cpu_slot():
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
        (output_coq_dir / "verification_log.txt").write_text(full_log, encoding="utf-8")
        return True, full_log
