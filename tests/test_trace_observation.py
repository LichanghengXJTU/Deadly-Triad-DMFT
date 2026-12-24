"""Classification T reports the RMS of pre-transition traces within each rollout."""

import ast
import sys
import types
import unittest
from pathlib import Path

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_compute_codes import _bind_skeleton_constants
from core.config_catalog import ConfigCatalog
from validators.trace_observation import normalize_trace_observation, validate_trace_observation


CATALOG = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")


def bound(spec, role):
    filename = "locked_micro_mc_skeleton.py" if role == "micro" else "locked_macro_dmft_skeleton.py"
    return _bind_skeleton_constants((ROOT / "src/templates" / filename).read_text(), spec)


def module(source):
    result = types.ModuleType("trace_probe")
    exec(compile(source, "trace_probe", "exec"), vars(result))
    result.incoming = []
    result.weights = []
    if hasattr(result, "_cramer_quenched_functional_moments"):
        moments = result._cramer_quenched_functional_moments

        def record(*args, **kwargs):
            m, v, weights = moments(*args, **kwargs)
            result.weights.append(weights.clone())
            return m, v, weights

        result._cramer_quenched_functional_moments = record
    return result


def reference(source):
    """Capture each actual incoming value before the original recurrence."""
    tree = ast.parse(source)
    functions = {"microscopic_batch_step_gpu", "_ngq_functional_pushforward_step"}
    fn = next(f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name in functions)
    loop = next(n for n in fn.body if isinstance(n, ast.For) and "batch_B" in ast.unparse(n.iter))
    update = next(n for n in ast.walk(loop) if isinstance(n, ast.Assign)
                  and any(isinstance(t, ast.Name) and t.id == "F_work" for t in n.targets))
    lines = source.splitlines(keepends=True)
    lines.insert(update.lineno - 1, " " * update.col_offset + "incoming.append(F_work.clone())\n")
    return module("".join(lines))


class TestTraceObservation(unittest.TestCase):
    def test_other_protocols_unchanged(self):
        for cid in ("V0199", "V0233", "V0240"):
            spec = CATALOG.get(cid)
            for role in ("micro", "macro"):
                source = bound(spec, role)
                self.assertEqual(normalize_trace_observation(source, spec, role), source)

    def test_missing_or_changed_observation_is_rejected(self):
        spec = CATALOG.get("V0259")
        for role in ("micro", "macro"):
            old = bound(spec, role)
            new = normalize_trace_observation(old, spec, role)
            self.assertTrue(validate_trace_observation(new, spec, role)[0])
            self.assertEqual(normalize_trace_observation(new, spec, role), new)
            for bad in (old, new.replace("F_work / math.sqrt(batch_B)", "F_work"),
                        new.replace("trace_batch_rms.zero_()", "pass"),
                        new.replace('pt["terminal_trace_norm"]', 'pt["trace_norm"]'),
                        new.replace("trace_batch_rms=trace_batch_rms, ", "")):
                self.assertFalse(validate_trace_observation(bad, spec, role)[0])

    def test_actual_rollout_rms_and_parameter_invariance(self):
        spec = CATALOG.get("V0259")
        for role in ("micro", "macro"):
            source = bound(spec, role)
            for batch in (1, 4):
                with self.subTest(role=role, batch=batch):
                    old = reference(source)
                    new = module(normalize_trace_observation(source, spec, role))
                    args = dict(env_name="E2", feat_kind="G", N_dim=100, R_traj=32, batch_B=batch,
                                T_horizon=2 * batch, gamma=.9, sigma_mu=1., sigma_pi=.85,
                                eta_w=.15, eta_pi=.08, delta_m=.2, seed=1202, device_str="cpu")
                    if role == "macro":
                        args["Q_particles"] = 128
                    a, b = [getattr(mod, f"run_{role}_{'mc' if role == 'micro' else 'dmft'}_condition")(**args)
                            for mod in (old, new)]
                    self.assertEqual(len(old.incoming), 2 * batch)
                    self.assertEqual(len(a["curve"]), 3)
                    for n, (x, y) in enumerate(zip(a["curve"], b["curve"], strict=True)):
                        self.assertEqual(y["terminal_trace_norm"], x["trace_norm"])
                        self.assertAlmostEqual(y["terminal_trace_rms"], x["trace_rms"], places=12)
                        if n:
                            values = torch.stack(old.incoming[(n - 1) * batch:n * batch])
                            rms = values.square().mean(0).sqrt()
                            if role == "macro":
                                self.assertTrue(torch.equal(old.weights[n], new.weights[n]))
                                expected = float(old.weights[n] @ rms)
                            else:
                                expected = float(rms.mean())
                            self.assertAlmostEqual(y["trace_norm"], expected, places=12)
                            self.assertNotAlmostEqual(y["trace_norm"], y["terminal_trace_norm"])
                        else:
                            self.assertAlmostEqual(y["trace_norm"], x["trace_norm"], places=12)
                        for field in ("Vc", "Vu", "ubar", "cbar"):
                            self.assertTrue(torch.equal(a["checkpoints"][n][field], b["checkpoints"][n][field]))


if __name__ == "__main__":
    unittest.main()
