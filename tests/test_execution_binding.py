"""Verify that the approved input and every downloaded file belong to this run."""
from __future__ import annotations

import hashlib
import io
import json
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.proof_cache import candidates, prefixes
from core.server_orchestrator import RemoteGPUOrchestrator, host_key_options
from dmft_pool_runner import _archive_previous_drafts


def digest(data):
    return hashlib.sha256(data).hexdigest()


class ExecutionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.cid = "V0210"
        self.root = self.base / self.cid
        self.audit = self.root / "00_audit"
        self.compute = self.root / "04_compute_and_curves"
        self.results = self.compute / "results"
        self.results.mkdir(parents=True)
        self.audit.mkdir()
        self.grid = {"cells": [1]}
        names = ("micro_mc_impl.py", "macro_dmft_impl.py", "remote_grid_runner.py", "deadly_triad_grid.json")
        hashes = {}
        for name in names:
            body = (json.dumps(self.grid, indent=2) if name.endswith(".json") else name).encode()
            (self.compute / name).write_bytes(body)
            hashes[name] = digest(body)
        self.approval = dict(config_id=self.cid, digest="reviewed", sha256=hashes)
        self.receipt = self.audit / "execution_approval.json"
        self.receipt.write_text(json.dumps(self.approval))
        self.summary = dict(zip(("micro_code_sha256", "macro_code_sha256", "runner_sha256", "grid_sha256"),
                                hashes.values()))
        self.orch = RemoteGPUOrchestrator(dict(host="local", user="test", port=22,
                                               remote_python=sys.executable, remote_work_root="work"))
        self.kw = dict(config_id=self.cid, local_compute_dir=self.compute, grid_dict=self.grid,
                       runner_template_path=self.compute / names[2], approval=self.approval)

    def archive(self, omit=False, bad=False):
        staging = self.base / "staging"
        staging.mkdir()
        summary = dict(self.summary)
        if bad:
            summary["grid_sha256"] = "different"
        files = {"master_compute_summary.json": json.dumps(summary).encode(),
                 "grid_all_conditions_metrics.csv": b"new",
                 "contrast_lines_index.json": b"[]"}
        if not omit:
            files["macro_micro_averaged_curves.json.gz"] = b"fresh"
        with tarfile.open(staging / "results_payload.tar.gz", "w:gz") as tf:
            for suffix, data in files.items():
                item = tarfile.TarInfo("./" + self.cid + "_" + suffix)
                item.size = len(data)
                tf.addfile(item, io.BytesIO(data))
        return staging

    def test_modified_solver_cannot_reach_ssh(self):
        (self.compute / "micro_mc_impl.py").write_text("changed")
        with patch.object(self.orch, "_run_batched_ssh_transfer") as transfer:
            with self.assertRaisesRegex(ValueError, "changed"):
                self.orch.execute_remote_grid_and_fetch(**self.kw)
            transfer.assert_not_called()

    def test_missing_file_cannot_be_supplied_by_old_download(self):
        old = self.results / "V0210_macro_micro_averaged_curves.json.gz"
        old.write_bytes(b"old")
        for omit in (True, False):
            with patch.object(self.orch, "_run_batched_ssh_transfer", return_value=self.archive(omit, not omit)):
                with self.assertRaises(ValueError):
                    self.orch.execute_remote_grid_and_fetch(**self.kw)
                self.assertEqual(old.read_bytes(), b"old")

    def test_approved_download_is_fresh(self):
        old = self.results / "old.csv"
        old.write_bytes(b"old")
        with patch.object(self.orch, "_run_batched_ssh_transfer", return_value=self.archive()) as transfer:
            data = self.orch.execute_remote_grid_and_fetch(**self.kw)
            self.assertEqual(data["review_digest"], self.approval["digest"])
            persisted = self.results / "V0210_master_compute_summary.json"
            self.assertEqual(json.loads(persisted.read_text()), data)
            bundle = {name for path, name in transfer.call_args.kwargs["bundle_files"]}
            self.assertEqual(bundle, set(self.approval["sha256"]) | {"review.json"})
        self.assertFalse(old.exists())
        self.assertEqual(len(list(self.base.glob("superseded_results/V0210/*/old.csv"))), 1)

    def test_prefix_change_invalidates_proof(self):
        for section in ("01_microscopic_equations", "02_math_and_wolfram"):
            (self.root / section).mkdir()
        for ext in ("tex", "json"):
            (self.root / "01_microscopic_equations" / f"V0210_microscopic_equations.{ext}").write_text(ext)
        for ext in ("verified.json", "conclusion.tex", "derivation.wls"):
            (self.root / "02_math_and_wolfram" / f"Step01_{ext}").write_text(ext)
        sig = next(prefixes(self.root, self.cid, 1))[1]
        cache = self.base / "proofs" / self.cid / sig / "coq"
        cache.mkdir(parents=True)
        (cache / "proof.json").write_text(json.dumps(dict(config_id=self.cid, step=1, language="coq",
            source_sha256=sig, filename="Step01.v", proof_sha256=digest(b"example"))))
        proof = cache / "Step01.v"
        proof.write_bytes(b"example")
        self.assertEqual(len(list(candidates(self.root, self.cid, 1))), 1)
        proof.write_bytes(b"altered")
        with self.assertRaisesRegex(ValueError, "changed"):
            list(candidates(self.root, self.cid, 1))
        (self.root / "02_math_and_wolfram/Step01_conclusion.tex").write_text("new")
        self.assertEqual(list(candidates(self.root, self.cid, 1)), [])

    def test_regeneration_retains_cost_and_limits(self):
        for name in ("supervisor_attempt_01.json", "model_usage.jsonl"):
            (self.audit / name).write_text("record")
        _archive_previous_drafts(self.base, [self.cid])
        self.assertFalse(self.receipt.exists())
        self.assertEqual(len(list(self.base.glob("archive/V0210/*/00_audit/execution_approval.json"))), 1)
        for name in ("supervisor_attempt_01.json", "model_usage.jsonl"):
            self.assertEqual((self.audit / name).read_text(), "record")

    def test_host_key_pin_in_path_with_spaces(self):
        directory = self.base / "run directory"
        directory.mkdir()
        (directory / "known_hosts").touch()
        strict, option = host_key_options({"cluster_state_dir": str(directory)})
        self.assertEqual(strict, "StrictHostKeyChecking=yes")
        self.assertTrue(option.startswith('UserKnownHostsFile="'))
        self.assertTrue(option.endswith('known_hosts"'))


if __name__ == "__main__":
    unittest.main()
