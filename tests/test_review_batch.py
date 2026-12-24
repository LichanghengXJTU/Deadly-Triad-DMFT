"""The range controller must preserve supervisor submissions across interrupts."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.review_batch import ConfigCatalog, resume_flags


class ReviewBatchResume(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.base = Path(scratch.name)
        self.spec = ConfigCatalog(ROOT / 'data/linear_v_1584_configurations.tsv').get('211')
        self.audit = self.base / self.spec.config_id / '00_audit'
        self.audit.mkdir(parents=True)

    def test_first_run_uses_the_selected_derivation_path(self):
        self.assertEqual(resume_flags(self.base, self.spec, {}), ['--from-stage', '2'])
        (self.base / 'review_prefixes').touch()
        self.assertEqual(resume_flags(self.base, self.spec, {}), ['--from-stage', '3'])

    def test_missing_response_id_keeps_existing_history(self):
        attempt = self.audit / 'supervisor_attempt_01.json'
        attempt.write_text('{"digest":"lost-reply"}')
        with self.assertRaises(ValueError):
            resume_flags(self.base, self.spec, {})
        self.assertTrue(attempt.is_file())

    def test_valid_preflight_reuses_pair_and_checks_changes(self):
        pair = self.audit.parent / '04_compute_and_curves'
        pair.mkdir()
        files = ('micro_mc_impl.py', 'macro_dmft_impl.py')
        for name in files:
            (pair / name).write_text(name)
        (self.audit / 'code_preflight.json').write_text(json.dumps({
            "config_id": self.spec.config_id, "paired": "PRE_SSH_CONSISTENCY",
            "fp64": {r: f"SMOKE_{r.upper()}_4ENV_OK" for r in ("micro", "macro")},
            "sha256": {n: hashlib.sha256(n.encode()).hexdigest() for n in files},
        }))
        self.assertEqual(resume_flags(self.base, self.spec, {}),
                         ['--from-stage', '4', '--reuse-certified-stage4-code'])
        (pair / files[0]).write_text("changed")
        with self.assertRaises(ValueError):
            resume_flags(self.base, self.spec, {})
