"""Offline regression checks for approval binding, billing and PDF fidelity."""
import io
import json
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_latex_slots import formula_tokens
from core import supervisor as s
from core import independent_review as independent
from core.concurrency_guard import build_bounded_thread_env
from core.stateless_agent import StatelessAgentEngine
from core.usage import UsageLedger, usage_row
from core import manual_review as manual


class ReviewTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "V0210"
        self.audit = self.root / "00_audit"
        self.audit.mkdir(parents=True)
        self.spec = SimpleNamespace(config_id="V0210")
        self.cfg = dict(model="gpt-6.3-astra", reasoning_effort="max",
                        api_key="token-for-test-only", max_calls_per_config=3)
        self.ledger = UsageLedger(self.audit)
        self.bundle = dict(spec={"config_id": "V0210"}, units=["M1", "Step01"],
                           files={"micro.tex": "rho = L"})
        self.verdict = dict(config_id="V0210", findings=[], checks=[
            dict(unit="M1", checked="gaussian ratio"), dict(unit="Step01", checked="normalization")])
        mock = patch.object(s, "build_bundle", return_value=self.bundle)
        mock.start()
        self.addCleanup(mock.stop)
        # These tests exercise the real joint transport with an offline worker.
        for step in ("prepare", "read_slices"):
            worker = patch.object(independent, step, return_value={
                "overall": {"review": dict(self.verdict, findings=[])} })
            worker.start()
            self.addCleanup(worker.stop)

    def review(self, **kw):
        return s.supervise(self.spec, self.root, {}, None, self.cfg, self.ledger, **kw)

    def test_lossless_common_prefix_across_configurations(self):
        bodies = []
        for cid in ("V0210", "V0255"):
            files = {"catalog.py": "original", "entry.py": cid,
                     "macro_dmft_impl.py": cid + "\n# === END_MACRO_CONFIG_CONSTANTS ===\nadvance()",
                     "micro_mc_impl.py": cid + "\n# === END_CONFIG_SPEC_CONSTANTS ===\nupdate()"}
            text = s.ordered_input(dict(self.bundle, files=files))
            data = json.loads(text)
            rebuilt = dict(data["common"], **data["files"])
            for k, body in data["code_suffixes"].items():
                rebuilt[k] += body
            self.assertEqual(rebuilt, files)
            bodies.append(text.split(',"spec":')[0])
        self.assertEqual(*bodies)

    def test_endpoint_and_approval_reuse(self):
        response = dict(status="completed", model=self.cfg["model"],
                        usage=dict(input_tokens=100, output_tokens=20, input_tokens_details=dict(cached_tokens=10)),
                        output=[dict(type="message", content=[dict(type="output_text", text=json.dumps(self.verdict))])])
        with patch("urllib.request.urlopen", return_value=io.BytesIO(json.dumps(response).encode())) as send:
            first = self.review()
            self.assertEqual(self.review(resume_only=True), first)
            self.assertEqual(send.call_count, 1)
            req = send.call_args.args[0]
            self.assertEqual(req.full_url, "https://api.openai.com/v1/responses")
            self.assertNotIn(self.cfg["api_key"], req.data.decode())
            payload = json.loads(req.data)
            self.assertEqual(payload["reasoning"], {"effort": "max"})
            self.assertFalse(payload["store"])
            self.assertTrue(payload["stream"])
            self.assertTrue(payload["text"]["format"]["strict"])
            self.bundle["files"]["micro.tex"] += " + 1"
            with self.assertRaisesRegex(ValueError, "revision audit"):
                self.review(resume_only=True)
            self.assertEqual(send.call_count, 1)
        self.assertEqual(self.ledger.summary()["openai"]["records"], 1)
        for f in self.audit.iterdir():
            self.assertNotIn(self.cfg["api_key"], f.read_text())

    def test_interrupted_review_resumes_by_id_even_on_last_attempt(self):
        self.cfg.update(background=True, max_calls_per_config=1)
        pending = dict(id="resp_private1", status="queued")
        done = dict(pending, status="completed", model=self.cfg["model"],
                    usage=dict(input_tokens=35, output_tokens=10, input_tokens_details=dict(cached_tokens=0)),
                    output=[dict(type="message", content=[dict(type="output_text", text=json.dumps(self.verdict))])])
        terminal = io.BytesIO(json.dumps(done).encode())
        with patch.object(s, "_background_post", return_value=pending) as post, \
                patch.object(s.time, "sleep"), patch("urllib.request.urlopen",
                side_effect=[KeyboardInterrupt, TimeoutError, terminal]) as poll:
            with self.assertRaises(KeyboardInterrupt):
                self.review()
            self.assertFalse((self.audit / "execution_approval.json").exists())
            self.assertEqual(self.ledger.summary()["openai"]["records"], 0)
            self.bundle["files"]["micro.tex"] += " + 1"
            with self.assertRaisesRegex(ValueError, "earlier submission"):
                self.review()
            self.bundle["files"]["micro.tex"] = "rho = L"
            self.review()
            self.review(resume_only=True)
            self.assertEqual(poll.call_count, 3)
            self.assertEqual(post.call_count, 1)
            payload = json.loads(post.call_args.args[0].data)
            self.assertTrue(payload["background"])
            self.assertFalse(payload["store"])
            self.assertTrue(all(q.args[0].get_method() == "GET" and
                                q.args[0].full_url.endswith("/responses/resp_private1")
                                for q in poll.call_args_list))
        self.assertEqual(self.ledger.summary()["openai"]["records"], 1)

    def test_wrong_response_id_cannot_approve(self):
        self.cfg.update(background=True)
        with patch.object(s, "_background_post", return_value=dict(id="resp_1", status="queued")), \
                patch.object(s.time, "sleep"), patch("urllib.request.urlopen", return_value=io.BytesIO(
                    b'{"id":"resp_other","status":"completed"}')):
            with self.assertRaisesRegex(ValueError, "different response"):
                self.review()
        self.assertFalse((self.audit / "execution_approval.json").exists())

    def test_tls_handshake_retry_does_not_duplicate_post(self):
        self.cfg.update(background=True)
        with patch.object(s.http.client, "HTTPSConnection") as client, patch.object(s.time, "sleep"):
            conn = client.return_value
            conn.connect.side_effect = [OSError, OSError, None]
            conn.request.side_effect = TimeoutError
            with self.assertRaisesRegex(RuntimeError, "automatic retry"):
                self.review()
            self.assertEqual(conn.connect.call_count, 3)
            conn.request.assert_called_once()
            self.assertEqual(conn.request.call_args.args[:2], ("POST", "/v1/responses"))
        self.assertEqual(self.ledger.summary()["openai"]["unpriced_records"], 1)

    def test_stream_requires_final_status_and_bills_once(self):
        def stream(*events):
            wire = io.BytesIO(b"".join(b"data: " + json.dumps(e).encode() + b"\n\n" for e in events))
            wire.headers = {"Content-Type": "text/event-stream; charset=utf-8"}
            return wire
        delta = dict(type="response.output_text.delta", delta=json.dumps(self.verdict))
        response = dict(status="completed", model=self.cfg["model"],
                        usage=dict(input_tokens=500, output_tokens=99),
                        output=[dict(type="message", content=[dict(type="output_text", text=json.dumps(self.verdict))])])
        with self.assertRaisesRegex(ValueError, "final review event"):
            s._read_response(stream(delta))
        with self.assertRaisesRegex(ValueError, "Mismatched"):
            s._read_response(stream(dict(type="response.failed", response=response)))
        end = dict(type="response.completed", response=response)
        with patch("urllib.request.urlopen", return_value=stream(delta, end)) as send:
            self.review()
            self.review(resume_only=True)
            self.assertEqual(send.call_count, 1)
        self.assertEqual(self.ledger.summary()["openai"]["records"], 1)

    def test_reject_and_reuse_unchanged_findings(self):
        self.verdict["findings"].append(dict(unit="M1", file="micro.tex", excerpt="rho = L",
                                              contradiction="inconsistent sign", correction="restore sign"))
        with patch.object(s, "_request", return_value=self.verdict) as send:
            for _ in range(2):
                with self.assertRaisesRegex(ValueError, "individual decisions"):
                    self.review()
            self.assertEqual(send.call_count, 1)
        self.assertFalse((self.audit / "execution_approval.json").exists())

    def test_prohibit_unsubstantiated_finding_and_partial_coverage(self):
        self.verdict["findings"] = [dict(unit="M1", file="micro.tex", excerpt="invented",
                                         contradiction="claim", correction="fix")]
        with self.assertRaisesRegex(ValueError, "matching evidence"):
            s._validate(self.verdict, self.bundle)
        self.verdict["checks"].pop()
        with self.assertRaisesRegex(ValueError, "coverage"):
            s._validate(self.verdict, self.bundle)

    def test_abandoned_submission_cannot_be_retried_with_legacy_settings(self):
        self.cfg["max_calls_per_config"] = 12
        with patch("urllib.request.urlopen", side_effect=TimeoutError) as send:
            with self.assertRaisesRegex(RuntimeError, "automatic retry"):
                self.review()
            for _ in range(3):
                with self.assertRaisesRegex(ValueError, "Missing joint"):
                    self.review()
            send.assert_called_once()
        self.assertEqual(self.ledger.summary()["openai"]["unpriced_records"], 1)

    def test_user_authorized_final_audit_is_one_revision_only(self):
        prior = [{"digest": str(i), "review": self.verdict} for i in range(3)]
        digest = s._hash(s._canonical(s.review_payload(self.bundle, self.cfg["model"], "max")))
        for n, attempt in enumerate(prior, 1):
            s._save(self.audit / f"supervisor_attempt_{n:02d}.json", attempt)
        s._save(self.audit / "supervisor_extension.json", dict(
            config_id="V0210", authorized_by="user", final_input=digest,
            previous_attempts=s._hash(s._canonical(prior))))
        self.assertEqual(s.review_limit(self.audit, "V0210", prior, digest, 1), 1)
        self.assertEqual(s.review_limit(self.audit, "V0211", prior, digest), 3)
        self.assertEqual(s.review_limit(self.audit, "V0210", prior[::-1], digest), 3)
        self.assertEqual(s.review_limit(self.audit, "V0210", prior, digest), 4)
        with patch.object(s, "_request") as send:
            for attempt in prior:
                attempt.update(model=self.cfg["model"], effort="max")
            for n, attempt in enumerate(prior, 1):
                s._save(self.audit / f"supervisor_attempt_{n:02d}.json", attempt)
            with self.assertRaisesRegex(ValueError, "revision audit"):
                self.review()
            self.cfg["review_mode"] = "legacy"
            with self.assertRaisesRegex(ValueError, "independent"):
                self.review()
            send.assert_not_called()

    def test_truncation_is_charged_at_max(self):
        engine = StatelessAgentEngine("https://example.invalid", "test", ledger=self.ledger)
        response = dict(model="deepseek-flash-test", choices=[dict(finish_reason="length", message=dict(content=""))],
                        usage=dict(prompt_tokens=111, prompt_cache_hit_tokens=5, completion_tokens=222))
        with patch("urllib.request.urlopen", return_value=io.BytesIO(json.dumps(response).encode())) as send:
            with self.assertRaisesRegex(RuntimeError, "TRUNCATED"):
                engine._raw_stateless_http_call("step", "deepseek-flash", "unit", "data")
            self.assertEqual(json.loads(send.call_args.args[0].data)["reasoning_effort"], "max")
        entry = json.loads(self.ledger.path.read_text().splitlines()[-1])
        self.assertEqual((entry["model"], entry["response_model"]), ("deepseek-flash", "deepseek-flash-test"))
        self.assertGreater(self.ledger.summary()["deepseek"]["known_estimate_usd"], 0)

    def test_cost_bands_and_environment(self):
        def cost(n):
            return usage_row("openai", "gpt-6.3-astra", "review",
                             dict(input_tokens=n, output_tokens=10, input_tokens_details=dict(cached_tokens=1)))
        self.assertAlmostEqual(cost(272000)["estimated_usd"], (271999 * 8 + .4 + 400) / 1e6)
        self.assertAlmostEqual(cost(272001)["estimated_usd"], (272000 * 16 + .8 + 600) / 1e6)
        rates = []
        for hour in (1, 4, 6, 10):
            when = datetime(2026, 12, 23, hour, tzinfo=timezone.utc)
            rates.append(usage_row("deepseek", "deepseek-flash", "derive", {}, when.timestamp())["rates_per_million"][0])
        self.assertEqual(rates, [.30, .15, .30, .15])
        self.assertNotIn("OPENAI_API_KEY", build_bounded_thread_env(dict(OPENAI_API_KEY="private")))

    def test_pdf_math_preserves_commands_and_matrix_boundaries(self):
        self.assertEqual(formula_tokens(r"A=(I+B)"), formula_tokens(r"&A=\left(I\\ &\quad+B\right)"))
        for a, b in [(r"I+A", r"I-A"), (r"\mu n", r"\mun"), (r"\rho", r"\pi"),
                     (r"\begin{matrix}x&y\end{matrix}", r"\begin{matrix}x\\y\end{matrix}")]:
            self.assertNotEqual(formula_tokens(a), formula_tokens(b))

    def test_manual_review_requires_figures_conditions_and_current_files(self):
        evidence = dict(config_id="V0210", files={"step": "before"}, cells=list(range(104)))
        notes = {name: "read" for name in manual.SECTIONS}
        receipt = dict(approved=True, reviewer="reviewer", evidence=evidence, notes=notes)
        notes["figures"] = ""
        path = self.audit / "manual_review.json"
        with patch.object(manual, "evidence", return_value=evidence):
            path.write_text(json.dumps(receipt))
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                manual.verify(self.root)
            notes["figures"] = "Checked all seven suites"
            path.write_text(json.dumps(receipt))
            self.assertEqual(manual.verify(self.root), receipt)
            evidence["files"]["step"] = "after"
            with self.assertRaisesRegex(ValueError, "stale"):
                manual.verify(self.root)


if __name__ == "__main__":
    unittest.main()
