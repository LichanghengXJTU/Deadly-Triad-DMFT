"""Keep complete execution receipts local and publish the review without retrieval IDs."""
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from core.manual_review import _check_submissions, public_review


class ReviewProjectionTests(unittest.TestCase):
    def test_private_and_public_copies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            key = "00_audit/supervisor_attempt_01.json"
            path = root / key
            path.parent.mkdir()
            finding = {"findings": [{"location": "M2"}]}
            path.write_text(json.dumps(dict(digest="abc", model="test", review=finding,
                                            response_id="service-handle", private="hidden")))
            files = {key: hashlib.sha256(path.read_bytes()).hexdigest()}
            original = {"evidence": {"files": files}}
            self.assertFalse(_check_submissions(root, files, original))
            public = public_review(root, original)
            self.assertNotIn("service-handle", json.dumps(public))
            self.assertNotIn("hidden", json.dumps(public))
            self.assertEqual(public["public_submissions"][key]["review"], finding)
            self.assertEqual(_check_submissions(root, files, public), {key})
            path.unlink()
            self.assertEqual(_check_submissions(root, files, public), {key})
            public["public_submissions"][key]["response_id"] = "invalid"
            with self.assertRaises(ValueError):
                _check_submissions(root, files, public)
            public["public_submissions"].clear()
            with self.assertRaises(ValueError):
                _check_submissions(root, files, public)
