"""Offline tests of interrupted validation. Only the HTTP transport and CPU checks are faked."""
from __future__ import annotations

import io
import json
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_compute_codes import run_isolated_macro_dmft_code_agent
from core.config_catalog import ConfigCatalog
from core.stateless_agent import StatelessAgentEngine
from core.usage import UsageLedger


def timeout():
    return subprocess.TimeoutExpired(["private-test-program"], 2)


class ValidationTimeoutTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "V0239"
        self.audit = self.root / "00_audit"
        self.audit.mkdir(parents=True)
        self.calls = []
        self.args = dict(agent_id="Agent_Code_MacroDMFT_V0239", stage="Stage4", role="macro",
                         system_prompt="synthetic role", input_payload={"config_id": "V0239", "x": 1})

        def transport(req, **kwargs):
            self.calls.append(json.loads(req.data))
            n = len(self.calls)
            message = json.dumps(dict(config_id="V0239", slot_code=f"draft = {n}"))
            response = dict(choices=[dict(finish_reason="stop", message=dict(content=message))],
                            usage=dict(prompt_tokens=n * 100, completion_tokens=n * 10))
            return io.BytesIO(json.dumps(response).encode())

        fake = patch("core.stateless_agent.urllib.request.urlopen", side_effect=transport)
        fake.start()
        self.addCleanup(fake.stop)

    def engine(self, **options):
        options.setdefault("ledger", UsageLedger(self.audit))
        return StatelessAgentEngine("https://example.invalid", "synthetic", **options)

    def pending(self):
        files = list(self.audit.rglob("*.pending"))
        self.assertEqual(len(files), 1)
        return files[0]

    def macro(self):
        self.compute = self.root / "04_compute_and_curves"
        self.compute.mkdir()
        self.micro = self.compute / "micro_mc_impl.py"
        self.micro.write_text("# paired program")
        self.template = self.root / "template.py"
        self.template.write_text("# __CONFIG_ID__\n# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===\npass\n"
                                 "# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===\n")
        self.gates = Mock()
        self.checks = ("validate_macro_semantics", "validate_ast", "validate_parameter_mathematics",
                       "run_local_smoke_test", "run_cross_module_consistency_gate")
        for name in self.checks:
            getattr(self.gates, name).return_value = (True, "test accepted")
        self.gates.run_cross_module_consistency_gate.side_effect = [timeout(), timeout(), (True, "pair accepted")]
        spec = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv").get("V0239")
        return lambda engine: run_isolated_macro_dmft_code_agent(
            engine=engine, spec=spec, math_results=[], macro_template_path=self.template,
            code_validator=self.gates, output_compute_dir=self.compute, certified_micro_code_path=self.micro)

    def test_macro_timeout_never_accepts_or_reposts_and_reruns_every_gate(self):
        invoke = self.macro()
        target = self.compute / "macro_dmft_impl.py"
        for _ in range(2):
            engine = self.engine()
            with self.assertRaises(subprocess.TimeoutExpired) as exc:
                invoke(engine)
            self.assertNotIn("private-test-program", str(exc.exception))
            self.assertFalse(target.exists())
            self.assertFalse(engine._audit_records)
            draft = self.pending()
            self.assertEqual(stat.S_IMODE(draft.stat().st_mode), 0o600)
            self.assertIn(".cluster_state", draft.parts)
            self.assertNotIn("synthetic", draft.read_text())
            self.assertEqual(len(self.calls), 1)
        before = engine.ledger.path.read_bytes()
        engine = self.engine()
        self.assertEqual(invoke(engine)["pre_ssh_consistency_output"], "pair accepted")
        self.assertIn("draft = 1", target.read_text())
        self.assertTrue(all(getattr(self.gates, key).call_count == 3 for key in self.checks))
        self.assertFalse(draft.exists())
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(before, engine.ledger.path.read_bytes())
        rec, = engine._audit_records
        self.assertEqual((rec.attempt_count, rec.prompt_tokens, rec.completion_tokens), (1, 100, 10))
        self.assertFalse(rec.used_locked_fallback)

    def test_unrelated_skeleton_or_micro_program_cannot_consume_pending_macro(self):
        invoke = self.macro()
        with self.assertRaises(subprocess.TimeoutExpired):
            invoke(self.engine())
        for source in (self.micro, self.template):
            original = source.read_text()
            source.write_text(original + "\n# changed")
            with self.assertRaisesRegex(ValueError, "binding"):
                invoke(self.engine())
            source.write_text(original)
        self.assertTrue(self.pending().exists())
        self.assertEqual(len(self.calls), 1)

    def test_timeout_during_repair_keeps_attempt_and_provider_usage(self):
        check = Mock(side_effect=[(False, "wrong term", None), timeout(), (True, "ok", {"fixed": True})])
        with self.assertRaises(subprocess.TimeoutExpired):
            self.engine(escalation_model="repair").invoke_validated_agent(**self.args, validator_fn=check)
        engine = self.engine(escalation_model="repair")
        result = engine.invoke_validated_agent(**self.args, validator_fn=check)
        self.assertEqual(result, {"fixed": True})
        self.assertEqual(check.call_args_list[1], check.call_args_list[2])
        self.assertEqual(len(self.calls), 2)
        rec, = engine._audit_records
        self.assertEqual((rec.model, rec.attempt_count, rec.prompt_tokens, rec.completion_tokens),
                         ("repair", 2, 300, 30))
        self.assertEqual(engine.ledger.summary()["deepseek"]["records"], 2)

    def test_only_a_real_rejection_triggers_repair(self):
        check = Mock(side_effect=[timeout(), (False, "wrong sign", None), (True, "ok", None)])
        with self.assertRaises(subprocess.TimeoutExpired):
            self.engine().invoke_validated_agent(**self.args, validator_fn=check)
        result = self.engine().invoke_validated_agent(**self.args, validator_fn=check)
        self.assertEqual(result["slot_code"], "draft = 2")
        self.assertEqual(len(self.calls), 2)
        diagnostic = json.loads(self.calls[1]["messages"][1]["content"])["_gatekeeper_rejection_diagnostic"]
        self.assertEqual(diagnostic["latest_error"], "wrong sign")
        self.assertNotIn("Timeout", str(diagnostic))
        self.assertFalse(list(self.audit.rglob("*.pending")))

    def test_no_ledger_cannot_turn_a_timeout_into_a_repair_or_fallback(self):
        engine = self.engine(ledger=None, allow_locked_fallback=True)
        fallback = Mock()
        with self.assertRaises(subprocess.TimeoutExpired):
            engine.invoke_validated_agent(**self.args, validator_fn=Mock(side_effect=timeout()), fallback_builder=fallback)
        fallback.assert_not_called()
        self.assertFalse(engine._audit_records)
        self.assertEqual(len(self.calls), 1)
        self.assertFalse(list(self.audit.iterdir()))

    def test_other_prompts_configurations_and_models_have_separate_inputs(self):
        with self.assertRaises(subprocess.TimeoutExpired):
            self.engine().invoke_validated_agent(**self.args, validator_fn=Mock(side_effect=timeout()))
        pending = self.pending()
        changes = ({"agent_id": "other"}, {"input_payload": {"config_id": "V0240", "x": 1}},
                   {"input_payload": {"config_id": "V0239", "x": 2}}, {"system_prompt": "other"},
                   {"model": "other"}, {"stage": "different"}, {"role": "different"})
        for index, change in enumerate(changes, 2):
            args = {**self.args, **change}
            result = self.engine().invoke_validated_agent(**args, validator_fn=lambda obj: (True, "ok", None))
            self.assertEqual(result["slot_code"], f"draft = {index}")
        self.assertTrue(pending.exists())
        result = self.engine().invoke_validated_agent(**self.args, validator_fn=lambda obj: (True, "ok", None))
        self.assertEqual(result["slot_code"], "draft = 1")
        self.assertEqual(len(self.calls), 1 + len(changes))

    def test_hold_corruption_and_missing_payment_evidence_block_replay(self):
        check = Mock(side_effect=timeout())
        engine = self.engine()
        with self.assertRaises(subprocess.TimeoutExpired):
            engine.invoke_validated_agent(**self.args, validator_fn=check)
        path = self.pending()
        original = path.read_bytes()
        hold = self.audit / "hold"
        hold.touch()
        with self.assertRaisesRegex(RuntimeError, "pending"):
            engine.invoke_validated_agent(**self.args, validator_fn=check)
        hold.unlink()
        path.write_bytes(original.replace(b"draft = 1", b"draft = 9"))
        with self.assertRaisesRegex(ValueError, "Corrupt"):
            engine.invoke_validated_agent(**self.args, validator_fn=check)
        path.write_bytes(original)
        engine.ledger.path.write_text("")
        with self.assertRaisesRegex(ValueError, "usage"):
            engine.invoke_validated_agent(**self.args, validator_fn=check)
        self.assertEqual(check.call_count, 1)
        self.assertEqual(len(self.calls), 1)


if __name__ == "__main__":
    unittest.main()
