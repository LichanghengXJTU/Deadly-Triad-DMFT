"""Offline coverage and evidence checks against the actual solver templates."""
from copy import deepcopy
from pathlib import Path
import re
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.review_slices import review_slices, slice_units


def bundle(sampling="I", trace=False):
    templates = ROOT / "src/templates"
    spec = dict(config_id="Vtest", sampling=sampling, has_emphatic_trace=trace, behavior="D")
    steps = [f"Step{i:02d}" for i in range(1, 12 if trace else 11)]
    units = ([f"M{i}" for i in range(1, 11)] + steps
             + ["MasterChain", "micro_mc_impl", "macro_dmft_impl", "grid"])
    files = {
        "macro_dmft_impl.py": (templates / "locked_macro_dmft_skeleton.py").read_text(),
        "micro_mc_impl.py": (templates / "locked_micro_mc_skeleton.py").read_text(),
        "remote_grid_runner.py": (templates / "remote_grid_runner.py").read_text(),
        "micro.tex": r"\rho=L,\quad \tau=m_\mu-m_\pi",
        "entry.py": "raise AssertionError('Review material must never execute')",
        "model.cuh": "struct Model {};", "catalog.py": "SPEC = {}",
        "train_kernels.cu": "void train() {}", "deadly_triad_grid.json": '{"grid":"104"}',
        "MasterChain.lean": "theorem globalChain", "MasterChain.v": "Theorem globalChain.",
    }
    for step in steps:
        for suffix in ("_conclusion.tex", "_mapping.json", "_derivation.wls", ".v", ".lean"):
            key = step + suffix
            files[key] = f"  original {key} π\nsecond line\n"
    return dict(spec=spec, files=files, units=units)


class SliceTests(unittest.TestCase):
    def test_exact_original_units_and_evidence(self):
        b = bundle("M", True)
        before = deepcopy(b)
        assignments, texts = slice_units(b), review_slices(b)
        self.assertEqual(set(assignments), set(texts))
        self.assertEqual(len(texts), 10)
        self.assertEqual(set().union(*map(set, assignments.values())), set(b["units"]))
        self.assertEqual(assignments["operator"], b["units"][:10] + ["grid"])
        self.assertEqual(assignments["proof_chains"], ["MasterChain"])
        seen = set()
        for slug, text in texts.items():
            self.assertRegex(slug, "^[a-z0-9_]+$")
            units = assignments[slug]
            self.assertTrue(units)
            self.assertEqual(units, [unit for unit in b["units"] if unit in units])
            self.assertIn("Assigned units " + ", ".join(units), text)
            self.assertIn('"config_id":"Vtest"', text)
            self.assertIn("counterexample", text)
            self.assertIn("closure", text)
            for m in re.finditer(r"^FILE (\S+)(?: lines (\d+)-(\d+))?\n", text, re.M):
                name, first, last = m.groups()
                original = b["files"][name]
                if first:
                    original = "".join(original.splitlines(keepends=True)[int(first)-1:int(last)])
                self.assertTrue(original)
                self.assertTrue(text.startswith(original, m.end()), (slug, name, first, last))
                seen.add(name)
        self.assertEqual(seen, set(b["files"]))
        self.assertEqual(texts, review_slices(b))
        self.assertEqual(before, b)

    def test_each_transformation_has_both_proofs_and_adjacent_equations(self):
        for trace in (False, True):
            b = bundle("T", trace)
            texts = review_slices(b)
            for i in range(1, 12 if trace else 11):
                step = f"Step{i:02d}"
                slug = "path" if i <= 3 else "collective" if i <= 7 else "moments"
                self.assertIn(step, slice_units(b)[slug])
                for key, data in b["files"].items():
                    if key.startswith(step):
                        self.assertIn(f"FILE {key}\n{data}", texts[slug])
                self.assertIn(b["files"][step + "_mapping.json"], texts["proof_chains"])
            for i, slug in ((4, "path"), (3, "collective"), (8, "collective"), (7, "moments")):
                self.assertIn(b["files"][f"Step{i:02d}_conclusion.tex"], texts[slug])
            for ext in ("lean", "v"):
                self.assertIn(b["files"][f"MasterChain.{ext}"], texts["proof_chains"])
            for slug in ("moments", "proof_chains", "macro_transport", "macro_observables", "grid_window"):
                self.assertEqual("FILE Step11_conclusion.tex" in texts[slug], trace)

    def test_active_branches_and_checkpoint_comparison(self):
        for sampling, trace in (("I", False), ("M", False), ("T", False), ("T", True), ("M", True)):
            with self.subTest(sampling=sampling, trace=trace):
                b = bundle(sampling, trace)
                texts = review_slices(b)
                self.assertIn("def expand_grid_cells(", texts["operator"])
                self.assertIn("def microscopic_batch_step_gpu(", texts["micro_runtime"])
                self.assertIn("def _exec_micro_cell(", texts["micro_runtime"])
                self.assertIn("def compute_theoretical_c2_and_tmax(", texts["macro_edges"])
                self.assertIn("def _checkpoint_metrics(", texts["macro_observables"])
                self.assertIn("def _split_discrepancy(", texts["macro_observables"])
                self.assertIn(b["files"]["remote_grid_runner.py"], texts["grid_window"])
                update = texts["macro_transport"]
                self.assertEqual("def propagate_iid_gaussian_runtime(" in update, sampling == "I" and not trace)
                self.assertEqual("def propagate_markov_bridge_runtime(" in update, sampling != "I" and not trace)
                self.assertEqual("def _ngq_functional_pushforward_step(" in update, trace)
                self.assertEqual("def _cramer_quenched_functional_moments(" in update, trace)
                self.assertIn("def _gap_covariance(", update + texts["macro_edges"])
                self.assertEqual("def evaluate_closed_gaussian_observables_runtime(" in
                                 texts["macro_observables"], not trace)
                if trace:
                    self.assertIn("def _ngq_functional_pushforward_step(", texts["macro_edges"])
                    self.assertIn("resets" if sampling == "T" else "carries", update)
                else:
                    self.assertIn("def eval_conditional_edge_kernels_runtime(", texts["macro_edges"])
                self.assertIn("@torch.no_grad()\ndef ", update)
                # Detect accidental full-template fallbacks after a function rename.
                for slug, text in texts.items():
                    self.assertLess(len(text), 110_000, slug)

    def test_one_proof_change_is_local_and_cannot_be_omitted(self):
        b = bundle()
        initial = review_slices(b)
        b["files"]["Step05.lean"] += "theorem revised"
        changed = review_slices(b)
        self.assertEqual([k for k in changed if initial[k] != changed[k]], ["collective"])
        del b["files"]["Step05.v"]
        with self.assertRaisesRegex(KeyError, "Step05.v"):
            review_slices(b)
        b["units"].append("new_unit")
        with self.assertRaisesRegex(ValueError, "new_unit"):
            slice_units(b)

    def test_unfamiliar_layout_preserves_source_without_execution(self):
        b = bundle()
        body = "raise AssertionError()\n\ndef other_solver():\n    return 'last line'"
        b["files"]["macro_dmft_impl.py"] = body
        texts = review_slices(b)
        for name in ("macro_edges", "macro_transport", "macro_observables"):
            self.assertIn("FILE macro_dmft_impl.py lines 1-4\n" + body, texts[name])
