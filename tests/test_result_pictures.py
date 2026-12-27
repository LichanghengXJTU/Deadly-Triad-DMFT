"""Regression checks for the picture archive, including error text saved as PNG."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from package_result_pictures import RESULTS, SUMMARY, pictures


class GalleryTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.cid = "V0220"
        (self.root / "00_audit").mkdir()
        (self.root / RESULTS / "suite_figures").mkdir(parents=True)
        self.atlas = self.root / RESULTS / f"{self.cid}_all_conditions_atlas.png"
        self.files = [RESULTS / f"{self.cid}_{k}.png" for k in SUMMARY]
        self.files += [RESULTS / "suite_figures" / f"{self.cid}_S{i}_name.png" for i in range(1, 8)]
        for p in self.files:
            (self.root / p).write_bytes(p.name.encode())
        manifest = Path("00_audit/workflow_run_manifest.json")
        spec = dict(config_id=self.cid, behavior="D", sampling="M", kc="fixed", ka="unit", has_emphatic_trace=False)
        (self.root / manifest).write_text(json.dumps(dict(config_spec=spec)))
        hashes = {str(p): hashlib.sha256((self.root / p).read_bytes()).hexdigest()
                  for p in [manifest, *self.files]}
        receipt = dict(approved=True, evidence=dict(config_id=self.cid, files=hashes))
        (self.root / "00_audit/manual_review.json").write_text(json.dumps(receipt))

    def test_display_order_and_unchanged_bytes(self):
        info, files = pictures(self.root, self.cid)
        self.assertEqual(info["files"], [f"{self.cid}/{p.name}" for p in self.files])
        self.assertEqual(list(files), [(p.name, p.name.encode()) for p in self.files])

    def test_download_error_cannot_replace_original(self):
        self.atlas.write_text("The service is temporarily unable to handle this request. Please try again later.\n")
        with self.assertRaisesRegex(ValueError, "digest"):
            list(pictures(self.root, self.cid)[1])

    def test_incomplete_archive_is_rejected(self):
        (self.root / self.files[-1]).unlink()
        with self.assertRaisesRegex(ValueError, "S7"):
            pictures(self.root, self.cid)
