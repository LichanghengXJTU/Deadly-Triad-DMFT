"""
Automated Repository Integrity, English-Only Policy, Secret-Hygiene, and Core Module Suite
for Deadly Triad - DMFT.

Run via:
    python3 -m unittest discover -s tests -v
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from core.config_catalog import ConfigCatalog, compute_c2_and_tmax_theory, normalize_config_id
from core.config_loader import load_workflow_config
from schemas.step_contracts import build_dmft_step_contracts
from validators.coq_validator import CoqFormalValidator
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.lean_validator import LeanFormalValidator
from validators.symbol_validator import SymbolRegistryValidator
from validators.wolfram_validator import WolframSymbolicValidator


CJK_RE = re.compile(r"[\u4e00-\u9fff]")
SECRET_RE = re.compile(
    r"(sk-[A-Za-z0-9_-]{20,}|seetacloud\.com|matpool\.com|/(?:Users|home)/[\w.-]+/)",
    re.IGNORECASE,
)


class TestDeadlyTriadDMFTRepository(unittest.TestCase):
    def test_01_catalog_loads_all_1584_english_configs(self) -> None:
        tsv_path = REPO_ROOT / "data" / "linear_v_1584_configurations.tsv"
        self.assertTrue(tsv_path.exists(), f"Missing catalog TSV: {tsv_path}")
        catalog = ConfigCatalog(tsv_path)
        self.assertEqual(len(catalog), 1584)

        v1 = catalog.get("V0001")
        self.assertEqual(v1.dmft_route, "GAUSSIAN_10_STEP")
        self.assertEqual(v1.num_dmft_steps, 10)
        self.assertEqual(v1.expected_micro_eq_count, 6)

        v32 = catalog.get(normalize_config_id("32"))
        self.assertEqual(v32.config_id, "V0032")
        self.assertEqual(v32.dmft_route, "NGQ_11_STEP")
        self.assertEqual(v32.num_dmft_steps, 11)
        self.assertTrue(v32.has_emphatic_trace)
        self.assertEqual(v32.expected_micro_eq_count, 8)

    def test_02_analytical_c2_and_tmax_calculator(self) -> None:
        catalog = ConfigCatalog(REPO_ROOT / "data" / "linear_v_1584_configurations.tsv")
        v32 = catalog.get("V0032")
        theory = compute_c2_and_tmax_theory(
            spec=v32,
            gamma=0.995,
            delta_m=0.30,
            sigma_pi=0.80,
            sigma_mu=1.00,
            R_traj=10000,
            T_horizon=1000,
        )
        self.assertFalse(bool(theory["c2_satisfied_at_origin"]))
        self.assertIsNotNone(theory["theoretical_T_max_cramer"])
        self.assertAlmostEqual(float(theory["D_2"]), 1.36, places=6)

    def test_03_portable_public_config_has_no_secrets(self) -> None:
        pub_yaml = (REPO_ROOT / "configs" / "workflow_config.yaml").read_text(encoding="utf-8")
        self.assertIsNone(SECRET_RE.search(pub_yaml), "Leaked secret or local path in workflow_config.yaml!")
        self.assertIsNone(CJK_RE.search(pub_yaml), "CJK characters found in workflow_config.yaml!")

        cfg = load_workflow_config(REPO_ROOT / "configs" / "workflow_config.yaml")
        self.assertEqual(cfg["project"]["name"], "Deadly Triad - DMFT")
        self.assertTrue(Path(cfg["project"]["classification_tsv"]).exists())

    def test_04_contracts_and_validators_check_examples(self) -> None:
        catalog = ConfigCatalog(REPO_ROOT / "data" / "linear_v_1584_configurations.tsv")
        sym_val = SymbolRegistryValidator(SRC_ROOT / "schemas" / "master_symbol_registry.json")
        struct_val = DMFTStructuralValidator()
        wls_val = WolframSymbolicValidator("auto")
        lean_val = LeanFormalValidator("lean", "lake", REPO_ROOT / "formal_foundations" / "lean_workspace")
        coq_val = CoqFormalValidator("coqc", "coqchk", REPO_ROOT / "formal_foundations" / "coq_foundations")

        ex_dirs_present = sorted((REPO_ROOT / "examples").glob("V0*_*"))
        if not ex_dirs_present:
            self.skipTest("examples/ directory is temporarily empty during clean batch regeneration.")

        for cid in ("V0001", "V0032", "V0067", "V0086"):
            spec = catalog.get(cid)
            contracts = build_dmft_step_contracts(spec)
            self.assertEqual(len(contracts), spec.num_dmft_steps)
            ex_dir = spec.default_output_dir(REPO_ROOT)
            if not ex_dir.exists():
                continue

            # Stage 1 equation check
            m_json = json.loads(
                (ex_dir / "01_microscopic_equations" / f"{cid}_microscopic_equations.json").read_text(encoding="utf-8")
            )
            ok_st, msg_st = struct_val.validate_micro_system(spec, m_json["equations"])
            self.assertTrue(ok_st, msg_st)
            ok_sym, msg_sym = sym_val.validate_latex_formula(m_json["equations"][0]["latex"], f"{cid}_M1")
            self.assertTrue(ok_sym, msg_sym)

            # Stage 2 Wolfram Step01 check
            s1_wls = (ex_dir / "02_math_and_wolfram" / "Step01_derivation.wls").read_text(encoding="utf-8")
            ok_w, msg_w, checks = wls_val.verify_wls_script(s1_wls, f"{cid}_Step01")
            self.assertTrue(ok_w, msg_w)
            self.assertGreaterEqual(len(checks), 1)

            # Stage 3 static audits on MasterChain Lean & Coq
            lean_mc = (ex_dir / "03_formal_verification" / "lean4" / f"MasterChain_{cid}_DMFT.lean").read_text(encoding="utf-8")
            ok_l, msg_l, _ = lean_val.static_audit(lean_mc, f"{cid}_LeanMaster")
            self.assertTrue(ok_l, msg_l)

            coq_mc = (ex_dir / "03_formal_verification" / "coq" / f"MasterChain_{cid}_DMFT.v").read_text(encoding="utf-8")
            ok_c, msg_c, _ = coq_val.static_audit(coq_mc, f"{cid}_CoqMaster")
            self.assertTrue(ok_c, msg_c)

    def test_05_all_264_examples_complete_and_certified(self) -> None:
        ex_dirs = sorted((REPO_ROOT / "examples").glob("V0*_*"))
        if not ex_dirs:
            self.skipTest("examples/ directory is temporarily empty during clean batch regeneration.")
        self.assertEqual([d.name.split("_", 1)[0] for d in ex_dirs], [f"V{i:04d}" for i in range(1, 265)])
        for d in ex_dirs:
            cid = d.name.split("_", 1)[0]
            mf = json.loads((d / "00_audit" / "workflow_run_manifest.json").read_text(encoding="utf-8"))
            if "review_status" in mf:
                from core.manual_review import verify_tracked
                verify_tracked(d)
                self.assertNotIn("accuracy_alert", mf)
                self.assertTrue(mf["supervisor"]["digest"])
            self.assertIs(mf["all_gatekeepers_passed"], True, f"{cid} gatekeepers not marked passed")
            self.assertTrue(mf["zero_memory_sharing_enforced"], f"{cid} isolation flag false")
            self.assertTrue((d / "05_pdf_derivation" / f"{cid}_DMFT_Derivation_Conclusions.pdf").exists())
            self.assertTrue((d / "04_compute_and_curves" / "results" / f"{cid}_macro_vs_micro_verification.png").exists())
            self.assertTrue((d / "04_compute_and_curves" / "results" / f"{cid}_contrast_lines_panels.png").exists())
            self.assertTrue((d / "04_compute_and_curves" / "results" / f"{cid}_all_conditions_atlas.png").exists())

    def test_06_git_tracked_candidates_are_100_percent_english_and_secret_free(self) -> None:
        res = subprocess.run(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            self.skipTest("Git repository not initialized yet.")

        binary_exts = {".pdf", ".png", ".jpg", ".jpeg", ".gz"}
        cjk_violations = []
        secret_violations = []

        for rel_path in filter(None, res.stdout.split("\0")):
            fp = REPO_ROOT / rel_path
            if not fp.is_file():
                continue
            if CJK_RE.search(rel_path):
                cjk_violations.append(f"FILENAME: {rel_path}")
            if fp.suffix.lower() in binary_exts:
                continue
            txt = fp.read_text(encoding="utf-8", errors="ignore")
            if CJK_RE.search(txt):
                cjk_violations.append(rel_path)
            if SECRET_RE.search(txt):
                secret_violations.append(rel_path)

        self.assertEqual(cjk_violations, [], f"CJK text found in git-visible files: {cjk_violations[:10]}")
        self.assertEqual(secret_violations, [], f"Secrets/private paths found in git-visible files: {secret_violations[:10]}")


if __name__ == "__main__":
    unittest.main()
