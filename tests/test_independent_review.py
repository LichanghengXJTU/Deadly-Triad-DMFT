"""A changed input can never reuse approval or trigger another paid POST by itself."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from core import independent_review as review
from core import supervisor as full
from core.usage import UsageLedger


class IndependentReviewTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.audit = Path(temp.name)
        self.ledger = UsageLedger(self.audit)
        self.cfg = dict(model="gpt-6.3-astra", reasoning_effort="max", api_key="test",
                        worker={"base_url": "https://example.invalid", "api_key": "test"})
        self.bundle = dict(spec={"config_id": "V0203"}, units=["Step01", "Step02"],
                           files={"Step01_conclusion.tex": "rho=L", "Step02_conclusion.tex": "mass=1"})
        self.verdict = dict(config_id="V0203", checks=[dict(unit=u, checked="identity verified")
                                                     for u in self.bundle["units"]], findings=[])
        self.issue = dict(file="Step01_conclusion.tex", unit="Step01", excerpt="rho=L",
                          contradiction="An alleged B policy", correction="Use B")
        self.answers = {}
        def split(bundle):
            for unit in bundle["units"]:
                text = unit + "_conclusion.tex " + bundle["files"][unit + "_conclusion.tex"]
                yield unit, review.digest(text), text, dict(bundle, units=[unit])
        def worker(agent, model, system, prompt, **kw):
            self.assertEqual((model, kw["effort_override"]), ("deepseek-flash", "max"))
            unit = agent.split("_")[-1]
            ans = dict(self.verdict, checks=[c for c in self.verdict["checks"]
                                            if unit == "overall" or c["unit"] == unit],
                       findings=self.answers.get(unit, []))
            return json.dumps(ans), 1, 2, "stop"
        for name, obj, attr, func in [
            ("split", review, "jobs", split),
            ("worker", review.StatelessAgentEngine, "_raw_stateless_http_call", worker),
            ("post", full, "_request", lambda *args: self.verdict),
        ]:
            mock = patch.object(obj, attr, side_effect=func)
            self.addCleanup(mock.stop)
            setattr(self, name, mock.start())

    def run_review(self, replay=False):
        return review.run(self.bundle, self.audit, self.cfg, self.ledger, resume_only=replay)

    def test_one_call_offline_replay_and_only_changed_slice(self):
        receipt = self.run_review()
        self.cfg.pop("api_key")
        self.assertEqual(receipt, self.run_review(True))
        self.assertEqual(self.worker.call_count, 3)
        self.assertEqual(self.post.call_count, 1)
        self.bundle["files"]["Step02_conclusion.tex"] += " revised"
        with self.assertRaisesRegex(ValueError, "Missing independent check"):
            self.run_review(True)
        with self.assertRaisesRegex(ValueError, "revision audit"):
            self.run_review()
        self.assertEqual(self.worker.call_count, 5)
        self.assertEqual(self.post.call_count, 1)
        reviews = review.read_slices(self.bundle, self.audit)
        packet = review.joint_packet(self.bundle, reviews)
        prior = review.history(self.audit)
        path = self.audit / ("review_revision_" + review.digest([packet, reviews, prior]) + ".json")
        full._save(path, dict(config_id="V0203", reviewer="test", changes_checked="mass unchanged",
                              previous=prior[0]["digest"], current=review.digest(review.joint_payload(packet))))
        signed = self.run_review()
        self.assertNotEqual(receipt["digest"], signed["digest"])
        self.assertEqual(signed["model"], "deepseek-flash")
        self.assertEqual(signed, self.run_review(True))
        self.assertEqual(self.post.call_count, 1)
        path.unlink()
        with self.assertRaises(ValueError):
            self.run_review(True)

    def test_contradiction_needs_evidence_before_joint_review(self):
        self.answers["Step01"] = [self.issue]
        with self.assertRaisesRegex(ValueError, "individual decisions"):
            self.run_review()
        self.post.assert_not_called()
        reviews = review.read_slices(self.bundle, self.audit)
        packet = review.joint_packet(self.bundle, reviews)
        path = review.decision_path(self.audit, packet, reviews, [])
        decision = dict(config_id="V0203", reviewer="test", decisions={
            "Step01/1": dict(issue=review.digest(self.issue), disposition="refuted",
                             evidence="Behavior D is the single Gaussian in the classification.")})
        full._save(path, decision)
        receipt = self.run_review()
        self.assertEqual(self.run_review(True), receipt)
        self.assertEqual(self.post.call_count, 1)
        decision["decisions"]["Step01/1"]["evidence"] = ""
        full._save(path, decision)
        with self.assertRaises(ValueError):
            self.run_review(True)

    def test_single_joint_packet_keeps_code_and_theorem_bodies(self):
        self.bundle["files"].update({"macro_dmft_impl.py": "x = old + force",
                                     "Step01.lean": "theorem transition",
                                     "micro_mc_impl.py": "s = nxt",
                                     "remote_grid_runner.py": "check(window)"})
        self.run_review()
        packet = json.loads(self.post.call_args.args[1]["input"])
        self.assertEqual(packet["files"], self.bundle["files"])
        self.assertIn("overall", packet["independent_checks"])

    def test_coordinator_can_cite_json_escaped_worker_evidence(self):
        key = "remote_grid_runner.py"
        quote = 'point = mic["checkpoints"][n]\nreturn point'
        self.bundle["files"][key] = quote + "\nextra"
        finding = dict(self.issue, file=key, excerpt=quote)
        record = dict(model=review.MODEL, effort="max", input="id",
                      review=dict(self.verdict, findings=[finding]))
        text = json.dumps(finding)
        self.assertNotIn(quote, text)
        checked = review.check_slice(record, self.bundle, "id", text, citations=[(key, quote)])
        self.assertIs(checked, record)
        for citations in ([], [("other.py", quote)], [(key, quote[:-1])]):
            with self.assertRaisesRegex(ValueError, "outside"):
                review.check_slice(record, self.bundle, "id", text, citations=citations)
        self.bundle["files"][key] = "unrelated"
        with self.assertRaisesRegex(ValueError, "matching evidence"):
            review.check_slice(record, self.bundle, "id", text, citations=[(key, quote)])

    def test_rejection_never_reposts_or_changes_sources(self):
        initial = deepcopy(self.bundle)
        self.post.side_effect = lambda *args: dict(self.verdict, findings=[self.issue])
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "individual decisions"):
                self.run_review()
        self.assertEqual(self.post.call_count, 1)
        self.assertEqual(initial, self.bundle)
        self.assertFalse((self.audit / "execution_approval.json").exists())

    def test_worker_singleton_wrapper_preserves_every_finding(self):
        nested = dict(self.verdict, findings=[self.issue])
        self.assertEqual(review._parse_report(json.dumps([nested])), nested)
        for invalid in ([], [None], 1, [nested, self.verdict]):
            with self.assertRaises(ValueError):
                review._parse_report(json.dumps(invalid))
        only_one = dict(self.bundle, units=["Step01"])
        self.assertEqual(review._supported_findings(json.dumps([nested]), only_one,
                                                   "id", "Step01_conclusion.tex rho=L", ()),
                         [self.issue])

    def test_invalid_empty_array_cannot_clear_review(self):
        self.worker.side_effect = lambda *args, **kwargs: ("[]", 1, 2, "stop")
        with self.assertRaisesRegex(ValueError, "verifiable"):
            self.run_review()
        self.assertTrue(any("exact order" in call.args[3] for call in self.worker.call_args_list))
        self.post.assert_not_called()

    def test_malformed_reviews_never_release_a_job(self):
        self.answers["Step01"] = [dict(self.issue, excerpt="invented")]
        with self.assertRaisesRegex(ValueError, "verifiable"):
            self.run_review()
        self.post.assert_not_called()

    def test_invalid_joint_answer_keeps_reservation_but_not_a_review(self):
        self.post.side_effect = lambda *args: dict(self.verdict, checks=[])
        with self.assertRaisesRegex(ValueError, "coverage"):
            self.run_review()
        self.assertNotIn("review", review.history(self.audit)[0])
        self.bundle["files"]["Step01_conclusion.tex"] = "rho = L"
        with self.assertRaisesRegex(ValueError, "Missing joint"):
            self.run_review()
        self.post.assert_called_once()
        self.assertFalse((self.audit / "execution_approval.json").exists())

    def test_joint_excerpt_must_match_before_saving(self):
        wrong = dict(self.issue, excerpt="invented")
        self.post.side_effect = lambda *args: dict(self.verdict, findings=[wrong])
        with self.assertRaisesRegex(ValueError, "matching evidence"):
            self.run_review()
        self.assertNotIn("review", review.history(self.audit)[0])
        self.assertFalse((self.audit / "execution_approval.json").exists())

    def _replay_revision(self, prior):
        reports = review.read_slices(self.bundle, self.audit)
        packet = review.joint_packet(self.bundle, reports)
        path = self.audit / ("review_revision_" + review.digest([packet, reports, prior]) + ".json")
        full._save(path, dict(config_id="V0203", reviewer="test", changes_checked="checked changes",
                              previous=prior[-1]["digest"], current=review.digest(review.joint_payload(packet))))
        issues = review.questions(packet, reports, prior)
        if issues:
            full._save(review.decision_path(self.audit, packet, reports, prior),
                       dict(config_id="V0203", reviewer="test", decisions={
                           key: dict(issue=review.digest(issue), disposition="corrected",
                                     evidence="Rechecked updated equation.") for key, issue in issues.items()}))
        return review.verify(self.bundle, self.audit, reports, prior)

    def test_valid_revision_trace_cannot_replace_missing_joint_coverage(self):
        self.run_review()
        prior = review.history(self.audit)
        self.bundle["files"]["Step02_conclusion.tex"] = "mass = 1"
        with self.assertRaisesRegex(ValueError, "revision audit"):
            self.run_review()
        checks = prior[0]["review"]["checks"]
        for missing in ([], checks[::-1], [checks[0]] * 2,
                        [checks[0], dict(checks[1], checked="   ")], [checks[0], {}]):
            prior[0]["review"]["checks"] = missing
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "coverage"):
                self._replay_revision(prior)
        prior[0]["review"]["checks"] = checks
        self.assertEqual(self._replay_revision(prior)["model"], review.MODEL)
        with self.assertRaisesRegex(ValueError, "Missing joint"):
            self._replay_revision(prior + [{"digest": "unresolved"}])
        self.post.assert_called_once()

    def test_review_of_previous_draft_still_checks_unchanged_files(self):
        self.post.side_effect = lambda *args: dict(self.verdict, findings=[self.issue])
        with self.assertRaisesRegex(ValueError, "individual decisions"):
            self.run_review()
        prior = review.history(self.audit)
        self.bundle["files"]["Step01_conclusion.tex"] = "rho = L"
        with self.assertRaisesRegex(ValueError, "individual decisions"):
            self.run_review()
        signed = self._replay_revision(prior)
        self.assertEqual(signed, self.run_review())
        self.assertEqual(signed, self.run_review(True))
        for change in ({"excerpt": ""}, {"file": "missing.tex"}, {"file": "Step02_conclusion.tex"}):
            prior[0]["review"]["findings"] = [dict(self.issue, **change)]
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "matching evidence"):
                self._replay_revision(prior)
        self.post.assert_called_once()

    def test_legacy_format_change_cannot_count_as_a_correction(self):
        self.run_review()
        legacy = full.review_payload(self.bundle, self.cfg["model"], "max")
        prior = [dict(digest=review.digest(legacy), model=self.cfg["model"], effort="max",
                      review=dict(self.verdict, findings=[self.issue]))]
        with self.assertRaisesRegex(ValueError, "source change"):
            self._replay_revision(prior)
        prior[0]["review"]["findings"] = [dict(self.issue, excerpt="invented")]
        with self.assertRaisesRegex(ValueError, "matching evidence"):
            self._replay_revision(prior)
        self.post.assert_called_once()

    def test_feedback_replays_original_expression_and_respects_scope(self):
        key = "Step05_derivation.wls"
        actual = "Scompact = Tr[Dot[AKB, Umat]];"
        hidden = "other = Tr[Dot[AKB, Xmat]];"
        self.bundle["files"][key] = actual + "\n" + hidden
        invalid = dict(self.issue, file=key, excerpt="Tr[Dot[Transpose[AKB], Umat]]")
        msg = json.dumps(dict(findings=[invalid]))
        text = "FILE " + key + "\n" + actual
        feedback = review._quotation_feedback(msg, self.bundle, text)
        self.assertIn(actual, feedback)
        self.assertNotIn(hidden, feedback)
        self.assertNotIn(actual, review._quotation_feedback(msg, self.bundle, "unrelated"))
        self.assertEqual("", review._quotation_feedback("[]", self.bundle, text))
        with self.assertRaisesRegex(ValueError, "matching evidence"):
            full._validate(dict(self.verdict, findings=[invalid]), self.bundle)

    def test_identical_line_in_a_different_slice_is_not_evidence(self):
        text = "FILE micro.py lines 5-6\nscore()\nFILE macro.py lines 1-2\nvalue()"
        self.assertTrue(review._assigned_excerpt("micro.py", "score()", text, ()))
        self.assertFalse(review._assigned_excerpt("macro.py", "score()", text, ()))

    def test_repair_cannot_silently_drop_an_exact_objection(self):
        valid = self.worker.side_effect
        prev = []
        def drop_on_retry(agent, *args, **kwargs):
            if agent == "CrossCheck_Step01" and not prev:
                prev.append(agent)
                wrong = dict(self.verdict, checks=[], findings=[self.issue])
                return json.dumps(wrong), 0, 0, "stop"
            return valid(agent, *args, **kwargs)
        self.worker.side_effect = drop_on_retry
        with self.assertRaisesRegex(ValueError, "individual decisions"):
            self.run_review()
        self.post.assert_not_called()
        reports = review.read_slices(self.bundle, self.audit)
        self.assertEqual(reports["Step01"]["review"]["findings"], [self.issue])
        next(self.audit.glob("review_retry*.json")).unlink()
        with self.assertRaisesRegex(ValueError, "Missing review history"):
            review.read_slices(self.bundle, self.audit)

    def test_reworded_checks_cannot_count_as_an_equation_correction(self):
        self.post.side_effect = lambda *args: dict(self.verdict, findings=[self.issue])
        with self.assertRaisesRegex(ValueError, "individual decisions"):
            self.run_review()
        prior = review.history(self.audit)
        reports = review.read_slices(self.bundle, self.audit)
        reports["Step01"]["review"]["checks"][0]["checked"] += " again"
        packet = review.joint_packet(self.bundle, reports)
        path = review.decision_path(self.audit, packet, reports, prior)
        full._save(path, dict(config_id="V0203", reviewer="test", decisions={
            "astra1/1": dict(issue=review.digest(self.issue), disposition="corrected",
                             evidence="Reread the same equation.")}))
        with self.assertRaisesRegex(ValueError, "source change"):
            review.dispositions(self.audit, packet, reports, prior)
        self.post.assert_called_once()

    def test_lost_submission_does_not_repost(self):
        self.post.side_effect = OSError("lost")
        with self.assertRaises(OSError):
            self.run_review()
        with self.assertRaisesRegex(ValueError, "Missing joint"):
            self.run_review()
        self.assertEqual(self.post.call_count, 1)

    def test_pending_id_is_retrieved_before_revalidation_without_approval(self):
        self.run_review()
        prior = review.history(self.audit)[0]
        del prior["review"]
        prior["response_id"] = "resp_example"
        path = self.audit / "supervisor_attempt_01.json"
        full._save(path, prior)
        (self.audit / "execution_approval.json").unlink()
        result = {"model": self.cfg["model"], "status": "completed", "usage": {},
                  "output": [{"type": "message", "content": [
                      {"type": "output_text", "text": json.dumps(self.verdict)}]}]}
        with patch.object(full, "_poll", return_value=result) as poll:
            wrong = dict(prior, source_sha256={})
            full._save(path, wrong)
            with self.assertRaisesRegex(ValueError, "does not match"):
                review.retrieve_pending(self.bundle, self.audit, self.cfg, self.ledger)
            poll.assert_not_called()
            full._save(path, prior)
            with self.assertRaisesRegex(ValueError, "OPENAI_API_KEY"):
                review.retrieve_pending(self.bundle, self.audit, dict(self.cfg, api_key=""), self.ledger)
            poll.assert_not_called()
            self.assertEqual(review.retrieve_pending(self.bundle, self.audit, self.cfg, self.ledger),
                             prior["source_sha256"])
            self.assertIsNone(review.retrieve_pending(self.bundle, self.audit, self.cfg, self.ledger))
            poll.assert_called_once_with(self.cfg, "resp_example")
        self.assertFalse((self.audit / "execution_approval.json").exists())
        self.run_review()
        self.assertEqual(self.post.call_count, 1)

    def test_lost_attempt_file_does_not_authorize_a_new_submission(self):
        self.ledger.record("openai", self.cfg["model"], "Supervisor", {})
        with self.assertRaisesRegex(ValueError, "Missing supervisor history"):
            self.run_review()
        self.worker.assert_not_called()
        self.post.assert_not_called()
