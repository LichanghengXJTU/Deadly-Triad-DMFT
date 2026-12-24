"""
Positive Regression & 14-Category Negative Falsification Test Suite
for Deadly Triad - DMFT Gatekeepers (`tests/test_falsification_gatekeepers.py`).

Verifies that:
  1. Valid derivations, Wolfram scripts, Lean 4 / Coq 8.20 multi-sector & Behavior-B theorems,
     chained MasterChains, pure-FP64 dynamic-behavior compute skeletons, and single-line-first
     `<= 1.0pt` PDFs pass all gatekeepers cleanly.
  2. All 14 classes of deliberately broken mathematical derivations, formal proofs, compute
     implementations, and PDF layouts are 100% deterministically REJECTED.
"""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from agents.agent_coq_steps import build_coq_master_chain_source
from agents.agent_compute_codes import _bind_skeleton_constants, _inject_slot
from agents.agent_lean_steps import build_lean_master_chain_source
from core.config_catalog import ConfigCatalog
from core.config_loader import load_workflow_config
from run_workflow import _validate_comparison_metrics
from schemas.step_contracts import build_dmft_step_contracts
from validators.code_validator import ComputeCodeValidator
from validators.coq_validator import CoqFormalValidator
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.latex_pdf_validator import LatexFormulaSlotPDFValidator, audit_single_line_first_formatting
from validators.lean_validator import LeanFormalValidator
from validators.symbol_validator import SymbolRegistryValidator
from validators.wolfram_validator import WolframSymbolicValidator


class TestComparisonMetrics(unittest.TestCase):
    """Error magnitude has no effect on acceptance. Invalid measurements still fail."""

    def setUp(self):
        self.agg = dict(
            env_feature_4x4_median_dyn_l2_err_pct=1.e6,
            env_feature_4x4_median_noise_30kx30k_err_pct=1.e6,
            c2_satisfied_median_dyn_l2_err_pct=1.e6,
            c2_satisfied_median_noise_30kx30k_err_pct=1.e6,
            c2_satisfied_p95_dyn_l2_err_pct=1.e6,
            c2_satisfied_p95_noise_full_matrix_err_pct=1.e6,
            env_feature_4x4_c2_max_dyn_l2_err_pct=1.e6,
            global_valid_window_max_norm_order_ratio=1.e8,
            c2_satisfied_max_norm_order_ratio=1.e8,
            timescale_stress_max_norm_order_ratio=1.e8,
        )
        self.rows = [dict(cell_id=f"s{i}", pre_Tmax_dyn_l2_err_pct=1.e6,
                          pre_Tmax_noise_frob_err_pct=1.e6) for i in range(104)]
        self.summary = dict(config_id="V0019", total_grid_conditions=104,
                            aggregate_metrics=self.agg, conditions=self.rows)

    def test_all_large_finite_errors_are_data(self):
        self.assertIsNone(_validate_comparison_metrics("V0019", self.summary))
        self.rows[-1]["pre_Tmax_noise_frob_err_pct"] = None
        self.assertIsNone(_validate_comparison_metrics("V0019", self.summary))

    def test_invalid_or_missing_metric_is_not_hidden_by_large_finite_values(self):
        for obj, key in ((self.agg, "c2_satisfied_p95_noise_full_matrix_err_pct"),
                         (self.agg, "c2_satisfied_max_norm_order_ratio"),
                         (self.rows[-1], "pre_Tmax_noise_frob_err_pct")):
            saved = obj[key]
            for val in (float("nan"), float("inf"), -1, False, "3"):
                obj[key] = val
                with self.subTest(field=key, value=val), self.assertRaisesRegex(ValueError, key):
                    _validate_comparison_metrics("V0019", self.summary)
            obj[key] = saved
        del self.agg["c2_satisfied_median_dyn_l2_err_pct"]
        with self.assertRaisesRegex(ValueError, "missing required metric"):
            _validate_comparison_metrics("V0019", self.summary)

    def test_duplicate_condition_ids_fail(self):
        self.rows[-1] = self.rows[0]
        with self.assertRaisesRegex(ValueError, "incomplete"):
            _validate_comparison_metrics("V0019", self.summary)


class TestFalsificationGatekeepers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.wf_cfg = load_workflow_config(REPO_ROOT / "configs" / "workflow_config.yaml")
        tc = cls.wf_cfg["toolchains"]
        cls.catalog = ConfigCatalog(Path(cls.wf_cfg["project"]["classification_tsv"]))
        cls.sym_val = SymbolRegistryValidator(SRC_ROOT / "schemas" / "master_symbol_registry.json")
        cls.struct_val = DMFTStructuralValidator()
        cls.wls_val = WolframSymbolicValidator(str(tc.get("wolframscript_bin", "auto")))
        cls.lean_val = LeanFormalValidator(str(tc["lean_bin"]), str(tc["lake_bin"]), Path(tc["lean_workspace_dir"]))
        cls.coq_val = CoqFormalValidator(str(tc["coqc_bin"]), str(tc["coqchk_bin"]), Path(tc["coq_foundations_dir"]))
        cls.code_val = ComputeCodeValidator(str(tc["python_bin"]))
        cls.pdf_val = LatexFormulaSlotPDFValidator(str(tc["pdflatex_bin"]), cls.sym_val)

    @staticmethod
    def _valid_micro_eqs_v0067() -> list[dict[str, str]]:
        return [
            {
                "eq_id": "M1",
                "role": "Critic parameter update",
                "latex": r"w_{n+1} = w_n + \frac{\alpha_w}{B} \sum_{b=1}^{B} \rho_{n,b} \Delta_{n,b} \frac{\phi(s_{n,b})}{\sqrt{N}}",
            },
            {
                "eq_id": "M2",
                "role": "Actor parameter update",
                "latex": r"\theta_{n+1}^\pi = \theta_n^\pi + \frac{\alpha_\theta}{B} \sum_{b=1}^{B} \rho_{n,b} \Delta_{n,b} \frac{a_{n,b} - m_{\pi,n}(s_{n,b})}{\sigma_\pi^2} \frac{\psi(s_{n,b})}{\sqrt{M}}",
            },
            {
                "eq_id": "M3",
                "role": "Mixture behavior policy anchor with frozen baseline vector",
                "latex": r"\theta_{n+1}^\mu = \theta_n^\mu, \quad \mu_n(a \mid s) = (1 - \varepsilon)\pi_n(a \mid s) + \varepsilon \mu_0(a \mid s), \quad m_{\mu,n}(s) = b_\mu",
            },
            {
                "eq_id": "M4",
                "role": "TD residual with 1/sqrt(N) critic value field",
                "latex": r"\Delta_{n,b} = r_{n,b} + \gamma \frac{\phi(s'_{n,b})^\top w_n}{\sqrt{N}} - \frac{\phi(s_{n,b})^\top w_n}{\sqrt{N}}",
            },
            {
                "eq_id": "M5",
                "role": "Bounded mixture importance ratio with variance prefactor and unique policy gap sign",
                "latex": r"\tau_{n,b} = m_{\mu,n}(s_{n,b}) - m_{\pi,n}(s_{n,b}), \quad m_{\pi,n}(s) = \frac{\psi(s)^\top \theta_n^\pi}{\sqrt{M}}, \quad L_{n,b} = \frac{\sigma_\mu}{\sigma_\pi}\exp\!\left(\frac{(a_{n,b}-m_{\mu,n})^2}{2\sigma_\mu^2} - \frac{(a_{n,b}-m_{\pi,n})^2}{2\sigma_\pi^2}\right), \quad \rho_{n,b} = \frac{L_{n,b}}{(1 - \varepsilon)L_{n,b} + \varepsilon} \le \frac{1}{1 - \varepsilon} = \frac{4}{3}",
            },
            {
                "eq_id": "M6",
                "role": "Dynamic per-step mixture Markov kernel and stationary sampling law",
                "latex": r"P_{\mu_n} = (1 - \varepsilon) P_{\pi_n} + \varepsilon P_{\mu_0}, \quad q_{\mu_n}^\top P_{\mu_n} = q_{\mu_n}^\top, \quad s_{n,b} \sim q_{\mu_n}",
            },
        ]

    # =========================================================================
    # POSITIVE REGRESSION TESTS
    # =========================================================================
    def test_pos_01_valid_stage1_micro_systems(self) -> None:
        v67 = self.catalog.get("V0067")
        eqs67 = self._valid_micro_eqs_v0067()
        ok, msg = self.struct_val.validate_micro_system(v67, eqs67)
        self.assertTrue(ok, msg)
        for eq in eqs67:
            ok_s, msg_s = self.sym_val.validate_latex_formula(eq["latex"], eq["eq_id"])
            self.assertTrue(ok_s, msg_s)

    def test_pos_02_valid_dual_core_final_step_and_single_line_pdf(self) -> None:
        v67 = self.catalog.get("V0067")
        contracts = build_dmft_step_contracts(v67)
        final_ltx = (
            r"\text{(I) }\bar{X}_{n+1}^{\mathrm{macro}} = \bar{X}_n^{\mathrm{macro}} + D_n(q_{\mu_n}, P_{\mu_n}, \bar{m}_n^{\mathrm{macro}}, C_n^{\mathrm{macro}}), "
            r"\quad \bar{m}_{n+1}^{\mathrm{macro}} = K_{\mathrm{blk}} \bar{c}_{n+1}^{\mathrm{macro}} \\ "
            r"\frac{\partial P_{\mu_n}}{\partial m_{\pi,n}} = (1 - \varepsilon)\frac{\partial P_{\pi_n}}{\partial m_{\pi,n}}, "
            r"\quad \frac{\partial q_{\mu_n}}{\partial m_{\pi,n}} = \left(I - P_{\mu_n}^\top + \frac{1}{S}\mathbf{1}\mathbf{1}^\top\right)^{-1}\frac{\partial P_{\mu_n}^\top}{\partial m_{\pi,n}} q_{\mu_n} \\ "
            r"\text{(II) }P_{n+1}^{\mathrm{macro}} = (I + A_n) P_n^{\mathrm{macro}} (I + A_n)^\top + \Sigma_{n,\mathrm{step}}^{\mathrm{macro}}, "
            r"\quad \Sigma_{n,\mathrm{step}}^{\mathrm{macro}} = \frac{1}{B}\Sigma_{\mathrm{innov},n}, "
            r"\quad V_{c,n} = \sum_{z \in \{0,1\}} p_n^{(z)}\bigl(W_n^{(z)} + (\mu_n^{(z)} - \bar{c}_n)(\mu_n^{(z)} - \bar{c}_n)^\top\bigr), "
            r"\quad \|P_n^{\mathrm{macro}}\|_F^2 = \tr(K_a V_{c,n} K_b V_{c,n}^\top)"
        )
        ok_fin, msg_fin = self.struct_val.validate_math_step(
            spec=v67,
            step_index=10,
            step_code="Step10",
            conclusion_latex=final_ltx,
            prev_step_latex=r"\rho_{n,b} \le \frac{1}{1-\varepsilon} = \frac{4}{3}",
            derivation_notes="Dynamic mixture stationary law and dual core macroscopic equations.",
        )
        self.assertTrue(ok_fin, msg_fin)
        ok_fmt, msg_fmt = audit_single_line_first_formatting(final_ltx, "V0067_SLOT_STEP10")
        self.assertTrue(ok_fmt, msg_fmt)
        self.assertEqual(len(contracts), 10)

    def test_pos_03_valid_formal_4sector_and_behavior_b_kernel_compilation(self) -> None:
        v70 = self.catalog.get("V0070")  # (J, TD, B, I, unit, learned) -> 4 active sectors + Behavior B
        coq_s1 = (
            "From Coq Require Import Reals Lra.\n"
            "From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.\n"
            "Open Scope R_scope.\n"
            "Theorem V0070_step01_fgf_and_importance_ratio :\n"
            "  forall (Omega : Type) (E : NormExpectation Omega) (L N M D4 : nat) (X : Omega -> nat -> Param4)\n"
            "         (eps m_pi m_mu0 sig_pi sig_mu0 a : R),\n"
            "    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->\n"
            "    FGF_Z4 E L N M D4 X zero_sources4 = mkC 1 0 /\\\n"
            "    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps).\n"
            "Proof.\n"
            "  intros Omega E L N M D4 X eps m_pi m_mu0 sig_pi sig_mu0 a He0 He1 Hpi Hmu.\n"
            "  split.\n"
            "  - apply eq40_fgf4_zero_source_normalization.\n"
            "  - pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound\n"
            "                  eps m_pi m_mu0 sig_pi sig_mu0 a He0 He1 Hpi Hmu) as H43.\n"
            "    cbv zeta in H43; tauto.\n"
            "Qed.\n"
        )
        ok_cs, msg_cs, thms_c = self.coq_val.static_audit(coq_s1, "Step01")
        self.assertTrue(ok_cs, msg_cs)
        ok_csem, msg_csem = self.coq_val.validate_step_semantics(
            spec=v70,
            step_index=1,
            step_code="Step01",
            required_theorem="V0070_step01_fgf_and_importance_ratio",
            conclusion_latex="",
            coq_code=coq_s1,
        )
        self.assertTrue(ok_csem, msg_csem)
        ok_cc, msg_cc, _ = self.coq_val.compile_single_step_module("Step01", coq_s1)
        self.assertTrue(ok_cc, msg_cc)

        lean_s1 = (
            "import DMFTFoundations\n"
            "open Real BigOperators DMFTFoundations\n"
            "namespace ActiveProof\n"
            "theorem V0070_step01_fgf_and_importance_ratio\n"
            "    (Omega : Type) (E : NormExpectation Omega) (L N M D4 : ℕ) (X : Omega → ℕ → Param4)\n"
            "    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)\n"
            "    (he0 : 0 < eps) (he1 : eps < 1) (hpi : 0 < sig_pi) (hmu : 0 < sig_mu0) :\n"
            "    FGF_Z4 E L N M D4 X zero_sources4 = ⟨1, 0⟩ ∧\n"
            "    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ≤ 1 / (1 - eps) := by\n"
            "  refine ⟨eq40_fgf4_zero_source_normalization E L N M D4 X, ?_⟩\n"
            "  exact (eq43_behavior_B_mixture_importance_ratio_and_tight_bound eps m_pi m_mu0 sig_pi sig_mu0 a he0 he1 hpi hmu).2.1.2\n"
            "end ActiveProof\n"
        )
        ok_ls, msg_ls, _ = self.lean_val.static_audit(lean_s1, "Step01")
        self.assertTrue(ok_ls, msg_ls)
        ok_lsem, msg_lsem = self.lean_val.validate_step_semantics(
            spec=v70,
            step_index=1,
            step_code="Step01",
            required_theorem="V0070_step01_fgf_and_importance_ratio",
            conclusion_latex="",
            lean_code=lean_s1,
        )
        self.assertTrue(ok_lsem, msg_lsem)
        ok_lc, msg_lc, _ = self.lean_val.compile_single_step_module("Step01", lean_s1)
        self.assertTrue(ok_lc, msg_lc)
        _ = thms_c

    def test_pos_04_valid_compute_skeletons_pass_param_math_and_analytical_probes(self) -> None:
        mic_tpl = (SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py").read_text(encoding="utf-8")
        mac_tpl = (SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text(encoding="utf-8")
        mic_b, mic_e = "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ==="
        for cid in ("V0009", "V0067", "V0086"):
            spec = self.catalog.get(cid)
            b_mic = _bind_skeleton_constants(mic_tpl, spec)
            b_mac = _bind_skeleton_constants(mac_tpl, spec)
            mslot = b_mic.split(mic_b, 1)[1].split(mic_e, 1)[0].strip()
            mac_b = (
                "# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ==="
                if spec.dmft_route == "GAUSSIAN_10_STEP"
                else "# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
            )
            mac_e = (
                "# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ==="
                if spec.dmft_route == "GAUSSIAN_10_STEP"
                else "# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
            )
            dslot = b_mac.split(mac_b, 1)[1].split(mac_e, 1)[0].strip()
            self.assertTrue(self.code_val.validate_micro_semantics(mslot, spec)[0])
            self.assertTrue(self.code_val.validate_macro_semantics(dslot, spec)[0])
            self.assertTrue(self.code_val.validate_parameter_mathematics(b_mic, mslot, "micro", spec)[0])
            self.assertTrue(self.code_val.validate_parameter_mathematics(b_mac, dslot, "macro", spec)[0])
            with tempfile.TemporaryDirectory(prefix=f"pos04_{cid}_") as td:
                tdp = Path(td)
                (tdp / "micro_mc_impl.py").write_text(b_mic, encoding="utf-8")
                (tdp / "macro_dmft_impl.py").write_text(b_mac, encoding="utf-8")
                ok_sm1, msg_sm1 = self.code_val.run_local_smoke_test(tdp, "micro", spec=spec)
                self.assertTrue(ok_sm1, f"{cid} micro smoke failed: {msg_sm1}")
                ok_sm2, msg_sm2 = self.code_val.run_local_smoke_test(tdp, "macro", spec=spec)
                self.assertTrue(ok_sm2, f"{cid} macro smoke failed: {msg_sm2}")

    # =========================================================================
    # 14 NEGATIVE FALSIFICATION TESTS (MUST 100% REJECT)
    # =========================================================================
    def test_neg_01_stage1_missing_inv_sigma_pi_sq(self) -> None:
        v67 = self.catalog.get("V0067")
        eqs = self._valid_micro_eqs_v0067()
        eqs[1]["latex"] = (
            r"\theta_{n+1} = \theta_n + \frac{\alpha_\theta}{B} \sum_{b=1}^{B} \rho_{n,b} \Delta_{n,b} "
            r"(a_{n,b} - m_{\pi,n}(s_{n,b})) \frac{\psi(s_{n,b})}{\sqrt{M}}"
        )
        ok, _ = self.struct_val.validate_micro_system(v67, eqs)
        self.assertFalse(ok, "Failed to reject M2 missing 1/sigma_pi^2!")

    def test_neg_02_stage1_missing_sqrt_N_or_sqrt_M_scaling(self) -> None:
        v67 = self.catalog.get("V0067")
        eqs_no_n = self._valid_micro_eqs_v0067()
        eqs_no_n[0]["latex"] = r"w_{n+1} = w_n + \frac{\alpha_w}{B} \sum_{b=1}^{B} \rho_{n,b} \Delta_{n,b} \phi(s_{n,b})"
        self.assertFalse(self.struct_val.validate_micro_system(v67, eqs_no_n)[0], "Failed to reject M1 missing 1/sqrt(N)!")

        eqs_no_m = self._valid_micro_eqs_v0067()
        eqs_no_m[4]["latex"] = (
            r"\tau_{n,b} = m_{\mu,n}(s_{n,b}) - m_{\pi,n}(s_{n,b}), \quad m_{\pi,n}(s) = \psi(s)^\top \theta_n, "
            r"\quad \rho_{n,b} \le \frac{1}{1-\varepsilon} = \frac{4}{3}"
        )
        self.assertFalse(self.struct_val.validate_micro_system(v67, eqs_no_m)[0], "Failed to reject M5 missing 1/sqrt(M)!")

    def test_neg_03_stage1_missing_b_mu_or_learned_one_plus_or_unexpanded_unit(self) -> None:
        v67 = self.catalog.get("V0067")
        eqs_no_bmu = self._valid_micro_eqs_v0067()
        eqs_no_bmu[2]["latex"] = r"\mu_n(a \mid s) = (1-\varepsilon)\pi_n(a \mid s) + \varepsilon \mu_0(a \mid s), \quad m_{\mu,n}(s) = 0"
        self.assertFalse(self.struct_val.validate_micro_system(v67, eqs_no_bmu)[0], "Failed to reject missing b_mu!")

        eqs_unexpanded_unit = self._valid_micro_eqs_v0067()
        eqs_unexpanded_unit[0]["latex"] = (
            r"w_{n+1} = w_n + \frac{\alpha_w}{B} \sum_{b=1}^{B} k_c(s_{n,b}) \rho_{n,b} \Delta_{n,b} \frac{\phi(s_{n,b})}{\sqrt{N}}"
        )
        self.assertFalse(self.struct_val.validate_micro_system(v67, eqs_unexpanded_unit)[0], "Failed to reject unexpanded k_c on unit!")

        v04 = self.catalog.get("V0004")  # ka == 'learned'
        eqs_v04 = self._valid_micro_eqs_v0067() + [
            {
                "eq_id": "M7",
                "role": "Learned emphasis update missing 1 + offset",
                "latex": r"\eta_{n+1} = \eta_n + \frac{\alpha_\eta}{B}\sum_{b=1}^{B}(i(s'_{n,b}) + \gamma \rho_{n,b} f_{\eta,n}(s_{n,b}) - f_{\eta,n}(s'_{n,b}))\frac{\psi(s'_{n,b})}{\sqrt{M}}, \quad f_{\eta,n}(s) = \frac{\psi(s)^\top \eta_n}{\sqrt{M}}",
            }
        ]
        self.assertFalse(self.struct_val.validate_micro_system(v04, eqs_v04)[0], "Failed to reject learned f_eta missing 1 + offset!")

    def test_neg_04_reversed_tau_sign_in_stage1_or_stage2(self) -> None:
        v67 = self.catalog.get("V0067")
        eqs_rev = self._valid_micro_eqs_v0067()
        eqs_rev[4]["latex"] = eqs_rev[4]["latex"].replace(
            r"\tau_{n,b} = m_{\mu,n}(s_{n,b}) - m_{\pi,n}(s_{n,b})",
            r"\tau_{n,b} = m_{\pi,n}(s_{n,b}) - m_{\mu,n}(s_{n,b})",
        )
        self.assertFalse(self.struct_val.validate_micro_system(v67, eqs_rev)[0], "Failed to reject reversed tau sign in Stage 1!")

        ok_s2, _ = self.struct_val.validate_math_step(
            spec=v67,
            step_index=1,
            step_code="Step01",
            conclusion_latex=r"Z_4[0]=1, \quad \tau_{n,b} = m_{\pi,n}(s_{n,b}) - m_{\mu,n}(s_{n,b}), \quad \rho_{n,b} \le \frac{4}{3}",
            prev_step_latex="",
            derivation_notes="Step 1",
        )
        self.assertFalse(ok_s2, "Failed to reject reversed tau sign in Stage 2!")

    def test_neg_05_behavior_B_unbounded_exp_tau_sq_over_h_and_false_pole(self) -> None:
        v67 = self.catalog.get("V0067")
        bad_s9 = r"\mathbb{E}_{\mu}[\rho^2 \mid \tau] = \frac{\sigma_\mu^2}{\sigma_\pi \sqrt{h}} \exp\!\left(\frac{\tau^2}{h}\right), \quad v_{\mathrm{crit}} = \frac{h}{2} = 0.68"
        self.assertFalse(
            self.struct_val.validate_math_step(
                spec=v67, step_index=9, step_code="Step09", conclusion_latex=bad_s9, prev_step_latex="", derivation_notes=""
            )[0],
            "Failed to reject Behavior-A exp(tau^2/h) / v_crit=0.68 leak on Behavior B!",
        )
        bad_wls = "h = 2*sigmu^2 - sigpi^2; lhs = Exp[tau^2/h]; epsmix = 1/4;"
        self.assertFalse(
            self.wls_val.verify_step_semantics(spec=v67, step_index=9, step_code="Step09", conclusion_latex="", wls_code=bad_wls)[0],
            "Failed to reject Behavior-A tau^2/h in Wolfram script for Behavior B!",
        )

    def test_neg_06_behavior_B_false_upper_bound_4_or_inv_eps(self) -> None:
        v67 = self.catalog.get("V0067")
        bad_ltx = r"\mu_n = (1-\varepsilon)\pi_n + \varepsilon \mu_0, \quad \rho_{n,b} \le \frac{1}{\varepsilon} = 4"
        self.assertFalse(
            self.struct_val.validate_math_step(
                spec=v67, step_index=9, step_code="Step09", conclusion_latex=bad_ltx, prev_step_latex="", derivation_notes=""
            )[0],
            "Failed to reject 1/varepsilon = 4 bound in Stage 2 LaTeX!",
        )
        bad_wls = "epsmix = 1/4; ub = 1/epsmix;"
        self.assertFalse(
            self.wls_val.verify_step_semantics(spec=v67, step_index=1, step_code="Step01", conclusion_latex="", wls_code=bad_wls)[0],
            "Failed to reject 1/epsmix bound in Wolfram script!",
        )
        bad_coq = (
            "From Coq Require Import Reals.\n"
            "From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.\n"
            "Theorem V0067_step01_fgf_and_importance_ratio : forall eps : R, rho_mix_from_densities eps 1 1 <= 1 / eps.\n"
        )
        self.assertFalse(
            self.coq_val.validate_step_semantics(
                spec=v67, step_index=1, step_code="Step01", required_theorem="V0067_step01_fgf_and_importance_ratio", conclusion_latex="", coq_code=bad_coq
            )[0],
            "Failed to reject 1 / eps bound in Coq!",
        )

    def test_neg_07_step05_missing_quadratic_ka_squared(self) -> None:
        v02 = self.catalog.get("V0002")  # ka == 'fixed'
        bad_ltx = r"Q_{\pi\pi,n} = \frac{\alpha_\theta^2}{B} k_0(s) G_{\pi,n}^2 \psi(s)\psi(s)^\top"
        self.assertFalse(
            self.struct_val.validate_math_step(
                spec=v02, step_index=5, step_code="Step05", conclusion_latex=bad_ltx, prev_step_latex="", derivation_notes=""
            )[0],
            "Failed to reject linear k_0(s) (missing k_0(s)^2) in Step 5 LaTeX!",
        )
        bad_wls = "Qaa = ka * Gpi^2;"
        self.assertFalse(
            self.wls_val.verify_step_semantics(spec=v02, step_index=5, step_code="Step05", conclusion_latex="", wls_code=bad_wls)[0],
            "Failed to reject linear ka * Gpi^2 in Step 5 Wolfram!",
        )
        bad_coq = (
            "From Coq Require Import Reals.\n"
            "From V0001DMFT Require Import Step05_07_SaddlePoint_EffectiveAction.\n"
            "Open Scope R_scope.\n"
            "Theorem V0002_step05_order_params_and_hubbard_stratonovich : forall (N : nat) (ka Gpi : R), sumN N (fun _ => ka * Gpi ^ 2) = 0.\n"
        )
        self.assertFalse(
            self.coq_val.validate_step_semantics(
                spec=v02, step_index=5, step_code="Step05", required_theorem="V0002_step05_order_params_and_hubbard_stratonovich", conclusion_latex="", coq_code=bad_coq
            )[0],
            "Failed to reject linear ka * Gpi^2 in Step 5 Coq!",
        )

    def test_neg_08_final_step_missing_dual_core_or_p0_reset_or_exact_jacobian_or_ngq_quantile(self) -> None:
        v42 = self.catalog.get("V0042")  # Sampling == 'T'
        ltx_no_p0 = (
            r"\text{(I) }\bar{X}_{n+1}^{\mathrm{macro}} = \bar{X}_n^{\mathrm{macro}} + D_n(\bar{m}_n^{\mathrm{macro}}, C_n^{\mathrm{macro}}) \\ "
            r"\text{(II) }P_{n+1}^{\mathrm{macro}} = (I + A_n) P_n^{\mathrm{macro}} (I + A_n)^\top + \Sigma_{n,\mathrm{step}}^{\mathrm{macro}}"
        )
        self.assertFalse(
            self.struct_val.validate_math_step(
                spec=v42, step_index=10, step_code="Step10", conclusion_latex=ltx_no_p0, prev_step_latex="", derivation_notes=""
            )[0],
            "Failed to reject Sampling='T' final step missing p_0 = (1/S) 1 reset!",
        )

        v19 = self.catalog.get("V0019")  # ka == 'exact'
        ltx_no_jac = (
            r"\text{(I) }\bar{X}_{n+1}^{\mathrm{macro}} = \bar{X}_n^{\mathrm{macro}} + D_n(f_n^*(s), \bar{m}_n^{\mathrm{macro}}, C_n^{\mathrm{macro}}) \\ "
            r"\text{(II) }P_{n+1}^{\mathrm{macro}} = (I + A_n) P_n^{\mathrm{macro}} (I + A_n)^\top + \Sigma_{n,\mathrm{step}}^{\mathrm{macro}}"
        )
        self.assertFalse(
            self.struct_val.validate_math_step(
                spec=v19, step_index=10, step_code="Step10", conclusion_latex=ltx_no_jac, prev_step_latex="", derivation_notes=""
            )[0],
            "Failed to reject 'exact' final step missing resolvent Jacobian df_n^*/dm_pi!",
        )

        v32 = self.catalog.get("V0032")  # NGQ 11-step
        ltx_ngq_old = (
            r"\text{(I) }\bar{X}_{n+1}^{\mathrm{macro}} = \sum_{q=1}^{Q} \omega_{n,q} X_{n+1}^{(q)}, \quad T_{\max} = \frac{\ln R}{I(v_2)} \\ "
            r"\text{(II) }P_{n+1}^{\mathrm{macro}} = \sum_{q=1}^{Q} \omega_{n,q} \delta X_{n+1}^{(q)} \delta X_{n+1}^{(q)\top}"
        )
        self.assertFalse(
            self.struct_val.validate_math_step(
                spec=v32, step_index=11, step_code="Step11", conclusion_latex=ltx_ngq_old, prev_step_latex="", derivation_notes=""
            )[0],
            "Failed to reject NGQ Step 11 missing unified empirical quantile quenched hinge/Bessel operator!",
        )

    def test_neg_09_4sector_learned_degrading_to_3sector_Param3_in_lean_and_coq(self) -> None:
        v04 = self.catalog.get("V0004")  # 4 active sectors: w, theta_pi, theta_mu, eta
        bad_lean = (
            "import DMFTFoundations\nopen DMFTFoundations\nnamespace ActiveProof\n"
            "theorem V0004_step01_fgf_and_importance_ratio (N : ℕ) (X : ℕ → Param3) :\n"
            "    FGF_Z N X zero_sources = 1 := eq01_fgf_zero_source_normalization N X\n"
            "end ActiveProof\n"
        )
        self.assertFalse(
            self.lean_val.validate_step_semantics(
                spec=v04, step_index=1, step_code="Step01", required_theorem="V0004_step01_fgf_and_importance_ratio", conclusion_latex="", lean_code=bad_lean
            )[0],
            "Failed to reject 4-sector V0004 degrading to 3-sector Param3 in Lean 4!",
        )
        bad_coq = (
            "From Coq Require Import Reals.\nFrom V0001DMFT Require Import Step01_Microscopic_FGF.\n"
            "Theorem V0004_step01_fgf_and_importance_ratio : forall (N : nat) (X : nat -> Param3), FGF_Z N X zero_sources = 1.\n"
        )
        self.assertFalse(
            self.coq_val.validate_step_semantics(
                spec=v04, step_index=1, step_code="Step01", required_theorem="V0004_step01_fgf_and_importance_ratio", conclusion_latex="", coq_code=bad_coq
            )[0],
            "Failed to reject 4-sector V0004 degrading to 3-sector Param3 in Coq!",
        )

    def test_neg_10_pure_scalar_ring_toy_identity_and_2x2_toy_matrix(self) -> None:
        v01 = self.catalog.get("V0001")
        toy_coq_s5 = (
            "From Coq Require Import Reals Lra.\nOpen Scope R_scope.\n"
            "Theorem V0001_step05_order_params_and_hubbard_stratonovich : forall a b : R, (a + b)^2 = a^2 + 2*a*b + b^2.\n"
            "Proof. intros; ring. Qed.\n"
        )
        self.assertFalse(
            self.coq_val.validate_step_semantics(
                spec=v01, step_index=5, step_code="Step05", required_theorem="V0001_step05_order_params_and_hubbard_stratonovich", conclusion_latex="", coq_code=toy_coq_s5
            )[0],
            "Failed to reject pure-scalar `ring` toy identity in Coq Step05!",
        )
        toy_lean_s10 = (
            "import DMFTFoundations\nnamespace ActiveProof\n"
            "structure Mat2 where (a b c d : ℝ)\n"
            "theorem V0001_step10_closed_gaussian_macro_and_noise_matrix (x : ℝ) : x + 0 = x := by ring\n"
            "end ActiveProof\n"
        )
        self.assertFalse(
            self.lean_val.validate_step_semantics(
                spec=v01, step_index=10, step_code="Step10", required_theorem="V0001_step10_closed_gaussian_macro_and_noise_matrix", conclusion_latex="", lean_code=toy_lean_s10
            )[0],
            "Failed to reject 2x2 scalar toy matrix in Lean Step10!",
        )

    def test_neg_11_master_chain_skipping_step09_in_lean_and_coq(self) -> None:
        v01 = self.catalog.get("V0001")
        contracts = build_dmft_step_contracts(v01)
        req_lean = [c.required_lean_theorem for c in contracts]
        req_coq = [c.required_coq_theorem for c in contracts]

        partial_lean_records = [
            {
                "step_index": c.step_index,
                "step_code": c.step_code,
                "theorem_name": c.required_lean_theorem,
                "lean_code": f"theorem {c.required_lean_theorem} (x : ℝ) : x = x := rfl",
            }
            for c in contracts
            if c.step_index != 9
        ]
        bad_lean_mc = build_lean_master_chain_source(v01, partial_lean_records)
        self.assertFalse(
            self.lean_val.audit_master_chain_step_coverage(bad_lean_mc, req_lean, "V0001")[0],
            "Failed to reject Lean MasterChain skipping Step09!",
        )

        partial_coq_records = [
            {
                "step_index": c.step_index,
                "step_code": c.step_code,
                "theorem_name": c.required_coq_theorem,
                "coq_code": f"Theorem {c.required_coq_theorem} : forall x : R, x = x. Proof. reflexivity. Qed.",
            }
            for c in contracts
            if c.step_index != 9
        ]
        bad_coq_mc = build_coq_master_chain_source(v01, partial_coq_records)
        self.assertFalse(
            self.coq_val.audit_master_chain_step_coverage(bad_coq_mc, req_coq, "V0001")[0],
            "Failed to reject Coq MasterChain skipping Step09!",
        )

    def test_neg_12_two_phase_missing_one_minus_alpha0_normalization_rejected(self) -> None:
        v09 = self.catalog.get("V0009")  # (J, TD, A, I, exact, unit) -> two-phase i.i.d. on E3+/E3-
        mac_tpl = (SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text(encoding="utf-8")
        b_mac = _bind_skeleton_constants(mac_tpl, v09)
        # Implant the exact V0009/V0012/V0013 bug: omit dividing M1_01_v by p1_next = (1 - alpha0)!
        broken_mac = b_mac.replace(
            "mu1_next = (M1_11_v + M1_01_v) / max(p1_next, 1e-30)",
            "mu1_next = (M1_11_v + M1_01_v)",
        )
        with tempfile.TemporaryDirectory(prefix="neg12_v0009_") as td:
            tdp = Path(td)
            (tdp / "macro_dmft_impl.py").write_text(broken_mac, encoding="utf-8")
            ok_sm, _ = self.code_val.run_local_smoke_test(tdp, "macro", spec=v09)
            self.assertFalse(ok_sm, "Failed to reject two-phase step() missing 1/(1 - alpha0) normalization!")

    def test_neg_13_code_param_math_rejections(self) -> None:
        v67 = self.catalog.get("V0067")
        mic_tpl = (SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py").read_text(encoding="utf-8")
        b_mic = _bind_skeleton_constants(mic_tpl, v67)
        mic_b, mic_e = "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ==="
        mslot = b_mic.split(mic_b, 1)[1].split(mic_e, 1)[0].strip()

        # 13a. Inject float32 downcast
        self.assertFalse(
            self.code_val.validate_parameter_mathematics(b_mic + "\n_x = torch.float32\n", mslot, "micro", v67)[0],
            "Failed to reject float32 downcast!",
        )
        # 13b. Omit 1/sigma_pi^2 in actor score
        mslot_no_sig2 = mslot.replace("sig_pi2 = sigma_pi * sigma_pi", "sig_pi_lin = sigma_pi").replace("sig_pi2", "sig_pi_lin")
        b_mic_no_sig2 = _inject_slot(b_mic, mic_b, mic_e, mslot_no_sig2)
        self.assertFalse(
            self.code_val.validate_parameter_mathematics(b_mic_no_sig2, mslot_no_sig2, "micro", v67)[0],
            "Failed to reject actor update missing 1/sigma_pi^2!",
        )
        # 13c. Omit dynamic batched_behavior_laws_gpu on Behavior B
        mslot_frozen_q = (
            mslot.replace(
                "q_cur, q_cdf_cur, interest_cur = batched_behavior_laws_gpu(\n        env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu\n    )",
                "q_cur, q_cdf_cur, interest_cur = env_gpu['q'], env_gpu['q_cdf'], env_gpu['interest']",
            )
        )
        b_mic_frozen_q = _inject_slot(b_mic, mic_b, mic_e, mslot_frozen_q)
        self.assertFalse(
            self.code_val.validate_parameter_mathematics(b_mic_frozen_q, mslot_frozen_q, "micro", v67)[0],
            "Failed to reject frozen q_{mu_0} on Behavior B!",
        )

    def test_neg_14_pdf_3line_fragmented_short_formula_and_overfull_hbox_gt_1pt(self) -> None:
        v01 = self.catalog.get("V0001")
        contracts = build_dmft_step_contracts(v01)
        expected_ids = ["SLOT_MICRO_EQS"] + [c.slot_key for c in contracts]
        step_titles = {"SLOT_MICRO_EQS": "Stage 1: Microscopic Equations"}
        for c in contracts:
            step_titles[c.slot_key] = f"{c.step_code}: {c.title}"

        # 14a. Fragmented >=3-line short formula rejected
        frag_formula = r"Z_3[0] &= \int \mathrm{d}X \\ + 0 \\ + 0"
        ok_frag, _ = audit_single_line_first_formatting(frag_formula, "V0001_SLOT_STEP_01")
        self.assertFalse(ok_frag, "Failed to reject >=3-line fragmentation of a short formula!")

        # 14b. Positive clean single-line PDF compiles with <= 1.0pt Overfull \hbox
        clean_slots = {sid: r"Z_3[0] = 1" for sid in expected_ids}
        with tempfile.TemporaryDirectory(prefix="pos14_pdf_") as td_ok:
            ok_clean, msg_clean, pdf_p = self.pdf_val.validate_slots_and_compile(
                config_id="V0001",
                config_summary_tex=r"\mathrm{Obj}=J",
                dmft_route_title="10-Step Closed Gaussian DMFT",
                expected_slots=expected_ids,
                step_titles=step_titles,
                filled_slots=clean_slots,
                output_pdf_dir=Path(td_ok),
            )
            self.assertTrue(ok_clean, msg_clean)
            self.assertTrue(pdf_p.exists())

        # 14c. Oversized single-line formula exceeding 1.0pt Overfull \hbox rejected
        huge_term = " + ".join([rf"\alpha_w \Sigma_{{n,\mathrm{{step}}}}^{{\mathrm{{macro}}}}(s_{{{i}}})" for i in range(28)])
        bad_slots = dict(clean_slots)
        bad_slots["SLOT_STEP_01"] = rf"Z_3[0] = {huge_term}"
        with tempfile.TemporaryDirectory(prefix="neg14_pdf_") as td:
            ok_pdf, msg_pdf, _ = self.pdf_val.validate_slots_and_compile(
                config_id="V0001",
                config_summary_tex=r"\mathrm{Obj}=J",
                dmft_route_title="10-Step Closed Gaussian DMFT",
                expected_slots=expected_ids,
                step_titles=step_titles,
                filled_slots=bad_slots,
                output_pdf_dir=Path(td),
            )
            self.assertFalse(ok_pdf, f"Failed to reject Overfull \\hbox > 1.0pt! Got: {msg_pdf}")

    def test_pos_05_narrow_mu_fourth_moment_pole_and_dynamic_fiber_coq_eq36(self) -> None:
        import importlib.util

        # 5a. Narrow-mu regime (sigma_pi = 1.25 > sigma_mu = 1.0): C^2 holds (2*1^2 - 1.25^2 = 0.4375 > 0)
        # while 4th moment diverges (4*1^2 - 3*1.25^2 = -0.6875 < 0); macro w_norm must never collapse vs w_rms!
        v01 = self.catalog.get("V0001")
        mac_tpl = (SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text(encoding="utf-8")
        b_mac01 = _bind_skeleton_constants(mac_tpl, v01)
        with tempfile.TemporaryDirectory(prefix="pos05_narrow_mu_") as td:
            p01 = Path(td) / "macro_v01.py"
            p01.write_text(b_mac01, encoding="utf-8")
            sp01 = importlib.util.spec_from_file_location("mac_pos05_v01", str(p01))
            mod01 = importlib.util.module_from_spec(sp01)
            assert sp01 is not None and sp01.loader is not None
            sp01.loader.exec_module(mod01)
            res01 = mod01.run_macro_dmft_condition(
                env_name="E1", feat_kind="G", N_dim=128, R_traj=512, T_horizon=50, batch_B=10,
                gamma=0.95, delta_m=0.15, sigma_pi=1.25, sigma_mu=1.0, eta_w=0.12, eta_pi=0.06,
                Q_particles=256, device_str="cpu",
            )
            last_pt = res01["curve"][-1]
            self.assertGreater(last_pt["w_rms"], 0.05)
            ratio_w = last_pt["w_rms"] / max(last_pt["w_norm"], 1e-12)
            self.assertLess(ratio_w, 1.15, f"Narrow-mu kurtosis factor collapsed w_norm! ratio={ratio_w}")

        # 5b. Behavior B dynamic fiber preserves exact Coq-eq36 covariance matrix identity ||Cov(C_fib) - W|| <= 1e-11
        v67 = self.catalog.get("V0067")
        b_mac67 = _bind_skeleton_constants(mac_tpl, v67)
        with tempfile.TemporaryDirectory(prefix="pos05_behB_fib_") as td2:
            p67 = Path(td2) / "macro_v67.py"
            p67.write_text(b_mac67, encoding="utf-8")
            sp67 = importlib.util.spec_from_file_location("mac_pos05_v67", str(p67))
            mod67 = importlib.util.module_from_spec(sp67)
            assert sp67 is not None and sp67.loader is not None
            sp67.loader.exec_module(mod67)
            dev = mod67.torch.device("cpu")
            env67 = mod67.build_env_model("E2", 0.90, 0.20, 0.85, 1.00, dev)
            Phi = mod67.build_highdim_feature_table("S", "phi", 64, table_seed=0, device=dev)
            Psi = mod67.build_highdim_feature_table("S", "psi", 64, table_seed=0, device=dev)
            solver = mod67.ClosedGaussianMacroDMFT(
                env_gpu=env67, K_phi=Phi @ Phi.T, K_psi=Psi @ Psi.T,
                gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00,
                eta_w=0.15, eta_pi=0.08, batch_B=10, Q_particles=256,
            )
            for _ in range(3):
                self.assertTrue(solver.step())
            fib = env67.get("_iid_dyn_fibers")
            self.assertIsNotNone(fib)
            df = fib - solver.mu1_vec.unsqueeze(0)
            cov_emp = (df.T @ df) / float(fib.shape[0])
            cov_diff = float(mod67.torch.linalg.norm(cov_emp - solver.W1_mat).item())
            self.assertLess(cov_diff, 1e-10)


    def test_matrix_rows_starting_with_indexed_entries(self) -> None:
        from validators.latex_pdf_validator import _keep_related_rows

        body = r"\begin{pmatrix}[A_n]_{ww}\\[A_n]_{\mu w}\\[2pt]b\end{pmatrix}"
        expected = r"\begin{pmatrix}[A_n]_{ww}\\{}[A_n]_{\mu w}\\[2pt]b\end{pmatrix}"
        self.assertEqual(_keep_related_rows(body), expected)
        self.assertEqual(_keep_related_rows(expected), expected)

    def test_rollout_reset_preserves_frozen_segment_moments(self) -> None:
        import types
        import torch

        src = (SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text()
        for cid in ("V0186", "V0196"):
            model = types.ModuleType("tracked_rollout")
            exec(_bind_skeleton_constants(src, self.catalog.get(cid)), model.__dict__)
            dev = torch.device("cpu")
            K = model.build_asymptotic_limiting_gram("G", "psi", dev)
            env = model.build_env_model("E2", 0.9, 0.2, 0.85, 1.0, dev)
            solver = model.ClosedGaussianMacroDMFT(env, K, K, 0.9, 0.2, 0.85, 1.0, 0.15, 0.08, 3)
            # Each frozen node also admits an independent endpoint-conditioned
            # calculation. Their mixture must include the beta/force cross term.
            S, D = model.S, solver.D
            center = torch.linspace(-0.003, 0.003, D, dtype=torch.float64)
            spread = torch.zeros_like(center)
            spread[2*S] = 0.12
            p, mu, W = solver.p1_vec, solver.mu1_mat, solver.W1_ten
            def moments(law, m, v, det):
                _, m1, m2 = model.propagate_markov_bridge_runtime(
                    env_gpu=law, K_phi=K, K_psi=K, P_pows=solver.P_pows,
                    MZ_pows=solver.MZ_pows, Z_state=solver.Z_state, p_in=p,
                    mu_in=m.expand_as(mu), W_in=v.expand_as(W), alpha_mu=1.0,
                    alpha_pi_e0=0.0, gamma=0.9, delta_m=0.2, sigma_pi=0.85,
                    sigma_mu=1.0, eta_w=0.15, eta_pi=0.08, eta_y=0.15,
                    eta_f=0.08, batch_B=3, deterministic_c0=det,
                )
                return m1.sum(0), m2.sum(0)

            conditional = dict(solver.env)
            conditional.pop("_rollout_nodes")
            mixed = dict(solver.env)
            mixed["_rollout_nodes"] = torch.stack((spread, -spread)) / spread[2*S]
            first, second = moments(mixed, center, torch.outer(spread, spread), False)
            hi = moments(conditional, center + spread, W[0], True)
            lo = moments(conditional, center - spread, W[0], True)
            torch.testing.assert_close(first, (hi[0] + lo[0]) / 2, atol=1e-13, rtol=1e-11)
            torch.testing.assert_close(second, (hi[1] + lo[1]) / 2, atol=1e-13, rtol=1e-11)
            cross = second[2*S, :S] - first[2*S] * first[:S]
            self.assertGreater(cross.norm().item(), 1e-8)

    def test_behavior_d_uses_one_pre_batch_pair(self) -> None:
        import types
        import torch

        src = (SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text()
        device = torch.device("cpu")
        delta, rate, eta_pi = -0.2, 0.23, 0.08
        for cid in ("V0199", "V0215", "V0240"):
            with self.subTest(config=cid):
                model = types.ModuleType("coupled_gaussian")
                exec(_bind_skeleton_constants(src, self.catalog.get(cid)), model.__dict__)
                K = model.build_asymptotic_limiting_gram("G", "psi", device)

                def make_solver(step_size):
                    env = model.build_env_model("E2", 0.9, delta, 0.85, 1.0, device)
                    return model.ClosedGaussianMacroDMFT(
                        env, K, K, 0.9, delta, 0.85, 1.0, 0.15, step_size, 2,
                        eta_mu_track=rate, Q_particles=256,
                    )

                solver = make_solver(eta_pi)
                S = model.S
                actor, beta = slice(S, 2*S), slice(2*S, 3*S)
                I = torch.eye(solver.D, dtype=torch.float64)
                carry = rate * I[actor] + (1 - rate) * I[beta]
                pi, mu = 0.0, delta
                for n in range(3):
                    mean = carry @ solver.cbar
                    cov = carry @ solver.Vc @ carry.T
                    pi, mu = pi + eta_pi * 0.05 * (mu - pi), mu + rate * (pi - mu)
                    self.assertTrue(solver.step())
                    self.assertAlmostEqual(solver.alpha_pi_e0, pi)
                    self.assertAlmostEqual(solver.alpha_mu * delta, mu)
                    torch.testing.assert_close(solver.cbar[beta], mean, atol=1e-12, rtol=0)
                    torch.testing.assert_close(solver.Vc[beta, beta], cov, atol=1e-12, rtol=0)
                    if n == 0:
                        self.assertLess(solver.Vc[beta].abs().max().item(), 1e-12)
                        self.assertGreater(solver.Vc[actor, actor].trace().item(), 0)
                        half = make_solver(eta_pi / 2)
                        self.assertTrue(half.step())
                        torch.testing.assert_close(solver.cbar[actor], 2 * half.cbar[actor], atol=1e-12, rtol=1e-9)
                        torch.testing.assert_close(solver.Vc[actor, actor], 4 * half.Vc[actor, actor], atol=1e-12, rtol=1e-9)

    def test_behavior_t_carries_only_old_actor_moments(self) -> None:
        import types
        import torch

        src = (SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text()
        model = types.ModuleType("tracked_gaussian")
        exec(_bind_skeleton_constants(src, self.catalog.get("V0133")), model.__dict__)
        device = torch.device("cpu")
        K = model.build_asymptotic_limiting_gram("G", "psi", device)
        rate = 0.23
        solver = model.ClosedGaussianMacroDMFT(
            model.build_env_model("E2", 0.9, 0.2, 0.85, 1.0, device),
            K, K, 0.9, 0.2, 0.85, 1.0, 0.15, 0.08, 10, eta_mu_track=rate, Q_particles=256,
        )
        actor, beta = slice(128, 256), slice(256, 384)
        I = torch.eye(solver.D, dtype=torch.float64)
        carry = rate * I[actor] + (1.0 - rate) * I[beta]
        for n in range(1, 4):
            expected_mean = carry @ solver.cbar
            expected_cov = carry @ solver.Vc @ carry.T
            self.assertTrue(solver.step())
            self.assertAlmostEqual(solver.alpha_mu, (1.0 - rate) ** n)
            torch.testing.assert_close(solver.cbar[beta], expected_mean, atol=1e-12, rtol=0)
            torch.testing.assert_close(solver.Vc[beta, beta], expected_cov, atol=1e-12, rtol=0)
            if n == 1:
                self.assertGreater(solver.Vc[actor, actor].trace().item(), 0.0)
                self.assertLess(solver.Vc[beta, :].abs().max().item(), 1e-12)
            else:
                self.assertGreater(solver.Vc[beta, beta].trace().item(), 0.0)


if __name__ == "__main__":
    unittest.main()
