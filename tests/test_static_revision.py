"""Check static metrics from signed results without opening a workflow configuration."""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import audit_static_examples as audit


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def run_evidence(root):
    issues = {"stage4_code_and_gpu_metrics": [], "stage6_isolation_audit": []}
    audit._audit_run_evidence(root, root.name[:5], issues)
    return {k: v for k, v in issues.items() if v}


def signed_example(cid):
    # Before promotion, point DMFT_STATIC_EXAMPLES at the independently signed staging area.
    base = Path(os.environ.get("DMFT_STATIC_EXAMPLES", ROOT / "examples"))
    root = base / cid
    if not root.exists():
        root = next(base.glob(cid + "_*"))
    return root


class HistoricalAuditTests(unittest.TestCase):
    def test_discovers_staging_and_published_directories(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            self.assertEqual(audit._example_dirs(base), [])
            for name in ("V0205", "V0257_NonGaussian_NGQ_DMFT", "Vxxxxx", "archive"):
                (base / name).mkdir()
            (base / "V0206").touch()
            self.assertEqual([d.name for d in audit._example_dirs(base)],
                             ["V0205", "V0257_NonGaussian_NGQ_DMFT"])

    def test_original_198_run_records(self):
        for n in range(1, 199):
            cid = f"V{n:04d}"
            with self.subTest(cid=cid):
                root = next((ROOT / "examples").glob(cid + "_*"))
                self.assertEqual(run_evidence(root), {})

    def test_legacy_large_errors_are_data_without_half_split_discount(self):
        root = next((ROOT / "examples").glob("V0001_*"))
        summary = read(root / "04_compute_and_curves/results/V0001_master_compute_summary.json")
        for row in summary["conditions"]:
            row.update(full_T1000_noise_frob_err_pct=1.e6, max_mc_half_split_cov_pct=0.)
        self.assertIsNone(audit._check_summary("V0001", summary, {}, v2=False))
        summary["conditions"][-1]["full_T1000_noise_frob_err_pct"] = float("inf")
        with self.assertRaisesRegex(ValueError, "full_T1000_noise"):
            audit._check_summary("V0001", summary, {}, v2=False)

    def test_both_agent_lists_are_checked_individually(self):
        cid = "V0001"
        folder = next((ROOT / "examples").glob(cid + "_*")) / "00_audit"
        manifest = read(folder / "workflow_run_manifest.json")
        iso = read(folder / "agent_isolation_manifest.json")
        agents = iso.pop("agents")
        for name in ("agents", "agent_invocations"):
            with self.subTest(field=name):
                rows = {**iso, name: copy.deepcopy(agents)}
                audit._check_agents(cid, manifest, rows)
                rows[name][-1]["shared_history_messages"] = 1
                with self.assertRaisesRegex(ValueError, "isolation"):
                    audit._check_agents(cid, manifest, rows)


class RevisedAuditTests(unittest.TestCase):
    cid = "V0205"

    @classmethod
    def setUpClass(cls):
        cls.root = signed_example(cls.cid)
        directory = cls.root / "00_audit"
        if not (directory / "manual_review.json").is_file():
            raise unittest.SkipTest("Signed revision has not been promoted yet")
        cls.manifest = read(directory / "workflow_run_manifest.json")
        cls.isolation = read(directory / "agent_isolation_manifest.json")
        cls.summary = read(cls.root / "04_compute_and_curves/results" / f"{cls.cid}_master_compute_summary.json")

    def test_signed_comparisons_preserve_raw_errors(self):
        self.assertEqual(run_evidence(self.root), {})
        self.assertNotIn("accuracy_alert", self.manifest)
        self.assertIs(self.manifest["all_gatekeepers_passed"], True)
        self.assertEqual(self.manifest["gpu_aggregate_metrics"], self.summary["aggregate_metrics"])
        self.assertEqual(run_evidence(signed_example("V0240")), {})

    def test_half_split_and_full_horizon_cannot_discount_valid_window_errors(self):
        summary = copy.deepcopy(self.summary)
        for row in summary["conditions"]:
            row["max_mc_half_split_cov_pct"] = 1.e6
            row["full_T1000_noise_frob_err_pct"] = 0.
        self.assertIsNone(audit._check_summary(self.cid, summary, self.manifest, v2=True))
        self.assertEqual(summary["aggregate_metrics"], self.summary["aggregate_metrics"])

    def test_jointly_tampered_metrics_are_reconstructed_from_cells(self):
        summary = copy.deepcopy(self.summary)
        summary["aggregate_metrics"]["c2_satisfied_p95_noise_full_matrix_err_pct"] = 1.
        manifest = dict(self.manifest, gpu_aggregate_metrics=summary["aggregate_metrics"])
        with self.assertRaisesRegex(ValueError, "p95_noise_full_matrix"):
            audit._check_summary(self.cid, summary, manifest, v2=True)

    def test_protocol_and_approval_must_match(self):
        for key, value in (("comparison_protocol", None), ("review_digest", "changed"),
                           ("conditions", self.summary["conditions"][:-1])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                audit._check_summary(self.cid, dict(self.summary, **{key: value}), self.manifest, v2=True)

    def test_agent_records_are_mandatory_for_every_run(self):
        audit._check_agents(self.cid, self.manifest, self.isolation)
        with self.assertRaisesRegex(ValueError, "isolation"):
            audit._check_agents(self.cid, dict(self.manifest, all_gatekeepers_passed=False), self.isolation)
        for field, value in (("shared_history_messages", 1), ("isolated_context", False),
                             ("used_locked_fallback", True), ("validator_passed", False),
                             ("agent_id", self.isolation["agents"][0]["agent_id"])):
            iso = copy.deepcopy(self.isolation)
            iso["agents"][-1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                audit._check_agents(self.cid, self.manifest, iso)
        for iso in (dict(self.isolation, agents=[]), dict(self.isolation, all_gatekeepers_passed=False)):
            with self.assertRaises(ValueError):
                audit._check_agents(self.cid, self.manifest, iso)


if __name__ == "__main__":
    unittest.main()
