"""A fresh skeleton must never replace an already reviewed implementation."""
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from run_workflow import _approved_code_pair


class ApprovedResumeTests(unittest.TestCase):
    def test_replay_requires_both_hashes_and_configuration(self):
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            compute = root / "04_compute_and_curves"
            audit = root / "00_audit"
            audit.mkdir()
            spec = SimpleNamespace(config_id="V0212")
            self.assertFalse(_approved_code_pair(compute, spec, "a", "b"))
            sha = {name + "_impl.py": hashlib.sha256(code).hexdigest()
                   for name, code in (("micro_mc", b"a"), ("macro_dmft", b"b"))}
            (audit / "execution_approval.json").write_text(json.dumps(
                {"config_id": spec.config_id, "sha256": sha}))
            self.assertTrue(_approved_code_pair(compute, spec, "a", "b"))
            for cid, micro, macro in (("V0212", "a", "z"), ("V0212", "z", "b"), ("V0215", "a", "b")):
                with self.assertRaises(ValueError):
                    _approved_code_pair(compute, SimpleNamespace(config_id=cid), micro, macro)

    def test_stage4_replay_preserves_evidence_until_verification(self):
        from run_workflow import _prepare_resume
        with tempfile.TemporaryDirectory() as workspace:
            audit = Path(workspace)
            receipt = audit / "execution_approval.json"
            manifest = audit / "workflow_run_manifest.json"
            for stage, reuse, replay in ((4, True, True), (5, False, True),
                                         (4, False, False), (3, True, False)):
                receipt.write_text("receipt")
                manifest.write_text("stale")
                self.assertEqual(_prepare_resume(audit, from_stage=stage, reuse_code=reuse), replay)
                self.assertEqual(receipt.exists(), replay)
                self.assertFalse(manifest.exists())
            self.assertFalse(_prepare_resume(audit, from_stage=4, reuse_code=True))
            self.assertTrue(_prepare_resume(audit, from_stage=5, reuse_code=True))
