"""Offline reader exports using a synthetic Git checkout and release assets."""

import csv
import gzip
import hashlib
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import export_certified_benchmark_summary as benchmark
from scripts import summarize_all_conditions as suites
from core.manual_review import SECTIONS, verify


class ReaderExports(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.root = self.base / "examples/V0210_Gaussian_DMFT"
        self.out = self.base / "suites.csv"
        self.out.write_bytes(b"previous table\n")
        changes = patch.multiple(suites, EXAMPLES=self.root.parent, OUT_CSV=self.out)
        changes.start()
        self.addCleanup(changes.stop)
        audit = self.root / "00_audit"
        audit.mkdir(parents=True)
        results = self.root / "04_compute_and_curves/results"
        results.mkdir(parents=True)
        self.archive = results / "V0210_macro_micro_averaged_curves.json.gz"
        self.summary = results / "V0210_master_compute_summary.json"
        self.receipt = audit / "manual_review.json"
        manifest = dict(config_id="V0210", review_status="pending_manual_review",
                        all_gatekeepers_passed=True, dmft_route="GAUSSIAN_10_STEP",
                        config_spec={"behavior": "D"}, comparison_protocol=benchmark.PROTOCOL)
        (audit / "workflow_run_manifest.json").write_text(json.dumps(manifest))
        for key in ("execution_approval", "agent_isolation_manifest", "proof_correspondence"):
            (audit / f"{key}.json").write_text("{}")
        conditions = [dict(cell_id=f"cell{i:03d}", suite_id=f"S{i % 7 + 1}_fixture", batch_B=1,
                           comparison_protocol=benchmark.PROTOCOL, return_protocol=benchmark.RETURN)
                      for i in range(104)]
        (audit / "result_review.json").write_text(json.dumps(dict(conditions=104, condition_records=conditions)))
        agg = {f"{group}_median_{metric}": 0 for group in ("env_feature_4x4", "c2_satisfied")
               for metric in ("dyn_l2_err_pct", "noise_full_matrix_err_pct")}
        self.summary.write_text(json.dumps(dict(config_id="V0210", total_grid_conditions=104,
            conditions=conditions, aggregate_metrics=agg, comparison_protocol=benchmark.PROTOCOL,
            return_protocol=benchmark.RETURN)))
        self.payload = {c["cell_id"]: {"meta": c} for c in conditions}
        self.curves = gzip.compress(json.dumps(self.payload).encode())
        for lang, ext, name in (("lean4", "lean", "LEAN 4"), ("coq", "v", "COQ 8.20")):
            folder = self.root / "03_formal_verification" / lang
            folder.mkdir(parents=True)
            (folder / f"MasterChain_V0210_DMFT.{ext}").write_text("fixture")
            (folder / "verification_log.txt").write_text(f"=== {name} FORMAL VERIFICATION PASSED (fixture)")
        files = {str(p.relative_to(self.root)): hashlib.sha256(p.read_bytes()).hexdigest()
                 for p in self.root.rglob("*") if p.is_file()}
        files[str(self.archive.relative_to(self.root))] = hashlib.sha256(self.curves).hexdigest()
        for i in range(1, 8):
            files[f"04_compute_and_curves/results/suite_figures/V0210_S{i}.png"] = hashlib.sha256(b"png").hexdigest()
        evidence = dict(config_id="V0210", cells=sorted(self.payload), files=files)
        self.receipt.write_text(json.dumps(dict(approved=True, reviewer="test", evidence=evidence,
                                                notes=dict.fromkeys(SECTIONS, "fixture"))))

    def test_git_only_benchmark_and_git_plus_curves_suites(self):
        spec = SimpleNamespace(objective="J", solver="TD", behavior="D", sampling="I", kc="exact", ka="learned",
                               dmft_route="GAUSSIAN_10_STEP", num_dmft_steps=10, has_emphatic_trace=False)
        table = self.base / "benchmark.csv"
        args = ["export", "--examples-dir", str(self.root.parent), "--out-csv", str(table),
                "--out-readme", str(self.base / "README.md")]
        with patch.object(benchmark, "ConfigCatalog") as catalog, patch.object(sys, "argv", args), redirect_stdout(io.StringIO()):
            catalog.return_value.get.return_value = spec
            benchmark.main()
        with table.open() as f:
            self.assertEqual(next(csv.DictReader(f))["manual_review"], "approved")
        self.assertEqual(suites.collect(), [])
        self.archive.write_bytes(self.curves)
        self.assertEqual(len(suites.collect()), 104)
        with patch.object(suites, "CONFIG_IDS", {"V0210"}), redirect_stdout(io.StringIO()):
            self.assertEqual(suites.main(), 0)
        with self.out.open() as f:
            self.assertEqual([r["suite"] for r in csv.DictReader(f)], suites.SUITES)
        with self.assertRaises(ValueError):
            verify(self.root)

    def assert_refused(self, text):
        err = io.StringIO()
        with redirect_stderr(err):
            self.assertEqual(suites.main(), 2)
        self.assertIn(text, err.getvalue())
        self.assertEqual(self.out.read_bytes(), b"previous table\n")

    def test_missing_archive_and_incomplete_configuration_set(self):
        self.assert_refused("V0210")
        self.archive.write_bytes(self.curves)
        self.assert_refused("V0264")

    def test_present_assets_and_summary_must_be_bound(self):
        self.archive.write_bytes(self.curves + b"changed")
        self.assert_refused(self.archive.name)
        self.archive.write_bytes(self.curves)
        self.summary.write_bytes(self.summary.read_bytes() + b" ")
        self.assert_refused(self.summary.name)
        receipt = json.loads(self.receipt.read_text())
        del receipt["evidence"]["files"][str(self.summary.relative_to(self.root))]
        self.receipt.write_text(json.dumps(receipt))
        self.assert_refused("Unbound")

    def test_legacy_duplicate_conditions_and_missing_suite(self):
        self.receipt.unlink()
        manifest = self.root / "00_audit/workflow_run_manifest.json"
        for path in (manifest, self.summary):
            obj = json.loads(path.read_text())
            obj.pop("comparison_protocol")
            obj.pop("review_status", None)
            path.write_text(json.dumps(obj))
        self.archive.write_bytes(self.curves)
        rows = suites.collect()
        with patch.object(suites, "CONFIG_IDS", {"V0210"}):
            with patch.object(suites, "collect", return_value=rows + [rows[0]]):
                self.assert_refused("Duplicate conditions")
            for r in rows:
                r["suite"] = "S1"
            with patch.object(suites, "collect", return_value=rows):
                self.assert_refused("missing suites")
            self.payload["cell001"]["meta"]["cell_id"] = "cell000"
            self.archive.write_bytes(gzip.compress(json.dumps(self.payload).encode()))
            self.assert_refused("cell001")
            self.archive.write_bytes(gzip.compress(b'{"cell001":{}, "cell001":{}}'))
            self.assert_refused("Duplicate JSON key")


if __name__ == "__main__":
    unittest.main()
