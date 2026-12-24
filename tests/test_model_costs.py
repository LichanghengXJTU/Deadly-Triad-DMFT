"""A review in flight must not dilute the average cost of completed reviews."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from model_costs import submission_summary


class CostReportTests(unittest.TestCase):
    priced = dict(joint_attempts=1, earlier_attempts=0, openai_priced_receipts=1,
                  openai_unpriced=0, openai_estimated_usd=3.2, deepseek_estimated_usd=1.4,
                  deepseek_unpriced=2)

    def test_single_submission_group(self):
        rows = [self.priced, dict(self.priced, deepseek_estimated_usd=1.2),
                dict(self.priced, earlier_attempts=3, joint_attempts=0, openai_estimated_usd=15),
                dict(self.priced, openai_priced_receipts=0, openai_estimated_usd=0),
                dict(self.priced, openai_unpriced=1)]
        summary = submission_summary(rows)
        self.assertIn("submitted 3 OpenAI requests", summary)
        self.assertIn("workflow submitted 4", summary)
        self.assertIn("USD 4.5000", summary)
        self.assertIn("excludes 4 unpriced DeepSeek", summary)

    def test_no_completed_single_submission(self):
        summary = submission_summary([dict(self.priced, joint_attempts=0)])
        self.assertNotIn("average", summary)
