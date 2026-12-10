/-
=============================================================================
V0032DMFT/C2HorizonTheorem.lean
Complete Lean 4 Formalization of Theorem 1:
  Origin Non-Twice-Differentiability (C^{1, kappa-1} \ C^2(0)) of the
  Cumulant Generating Functional & Finite-Sample Quenched Cramer Horizon
(1-to-1 with tex/thm00..thm07_*.tex and PART II of
 Week3_NonGaussian_Quenched_DMFT_and_C2Theorem.v, plus Mathlib HasDerivAt,
 ContinuousOn / Intermediate-Value & Strict-Convexity uniqueness of kappa in (1,2),
 Filter.Tendsto divergence to -infinity, and complete Main Theorem synthesis.)
0 sorry, 0 custom axioms.
=============================================================================
-/
import V0032DMFT.V0032MicroAndNGQDMFT
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace V0032DMFT

/-! ## Section 1. Definitions & Cumulant / Multiplicative Kernel Identities (`thm00`) -/

/-- Effective Mellin variance kernel `D_p := (1 - p) * sig_pi^2 + p * sig_mu^2`. -/
def mellin_D (sig_pi sig_mu p : ℝ) : ℝ :=
  (1 - p) * sig_pi ^ 2 + p * sig_mu ^ 2

/-- Closed-form Gaussian policy log-moment (Mellin CGF) function `Lambda(p; tau)` (`thm02`):
    `Lambda(p; tau) = p * log gamma + N_act * [p * log(sig_mu / sig_pi) - (1/2) * log(D_p / sig_pi^2)]`
    `                 + p * (p - 1) * tau^2 / (2 * D_p)`. -/
def mellin_Lambda (gamma sig_pi sig_mu tau : ℝ) (N_act : ℕ) (p : ℝ) : ℝ :=
  let D_p := mellin_D sig_pi sig_mu p
  p * Real.log gamma +
    (N_act : ℝ) * (p * Real.log (sig_mu / sig_pi) - (1 / 2 : ℝ) * Real.log (D_p / sig_pi ^ 2)) +
    (p * (p - 1) * tau ^ 2) / (2 * D_p)

/-- Exact exponentiated Mellin moment amplification factor `M(p; tau) = exp(Lambda(p; tau))` (`thm01`). -/
def mellin_M (gamma sig_pi sig_mu tau : ℝ) (N_act : ℕ) (p : ℝ) : ℝ :=
  Real.exp (mellin_Lambda gamma sig_pi sig_mu tau N_act p)

/-- Closed-form critical discount factor `gamma_crit(tau)` (`thm02`, `thm07`):
    `gamma_crit(tau) = (sig_pi * sqrt(2*sig_mu^2 - sig_pi^2) / sig_mu^2)^(N_act / 2)`
    `                  * exp(- tau^2 / (2 * (2*sig_mu^2 - sig_pi^2)))`. -/
def gamma_crit (sig_pi sig_mu tau : ℝ) (N_act : ℕ) : ℝ :=
  ((sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) / (sig_mu ^ 2)) ^ ((N_act : ℝ) / 2) *
    Real.exp (-(tau ^ 2) / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)))

/-- Closed-form Cramér large-deviation rate `I(v_2)` at the second-moment group velocity `v_2 = Lambda'(2; tau)` (`thm01`, `thm04`):
    `I(v_2) = N_act * [(1/2) * log((2*sig_mu^2 - sig_pi^2) / sig_pi^2) - (sig_mu^2 - sig_pi^2) / (2*sig_mu^2 - sig_pi^2)]`
    `         + 2 * sig_mu^2 * tau^2 / (2*sig_mu^2 - sig_pi^2)^2`. -/
def cramer_rate_Iv2 (sig_pi sig_mu tau : ℝ) (N_act : ℕ) : ℝ :=
  let D_2 := 2 * sig_mu ^ 2 - sig_pi ^ 2
  (N_act : ℝ) * ((1 / 2 : ℝ) * Real.log (D_2 / sig_pi ^ 2) - (sig_mu ^ 2 - sig_pi ^ 2) / D_2) +
    (2 * sig_mu ^ 2 * tau ^ 2) / (D_2 ^ 2)

/-- Finite-sample `R` quenched second-moment self-averaging horizon `ell_{*,2}(R) = log R / I(v_2)` (`thm01`),
    explicitly parameterized with feature width `_N` to verify `partial_N ell_{*,2}(R) = 0`. -/
def quenched_horizon_l2 (sig_pi sig_mu tau : ℝ) (N_act : ℕ) (R_ens : ℝ) (_N : ℕ) : ℝ :=
  Real.log R_ens / cramer_rate_Iv2 sig_pi sig_mu tau N_act

/-- Multi-step multiplicative trace propagation kernel `Pi_t = prod_{u=0}^{t-1} (gamma * rho_u)` (`thm00`). -/
def trace_prod_kernel (t : ℕ) (gamma : ℝ) (rho_seq : ℕ → ℝ) : ℝ :=
  prodN t (fun u => gamma * rho_seq u)

/-- **Theorem P0 (`thm00_policy_cov_and_cgf_defs.tex`)**:
    Cumulant Generating Functional 2nd-cumulant non-negativity (`m2 - m1^2 >= 0` under Cauchy-Schwarz),
    2-step and arbitrary `t`-step multiplicative trace product to additive log-sum identity
    `Pi_t = exp(sum_{u=0}^{t-1} log(gamma * rho_u))`. -/
theorem week3_thm00_cgf_cumulant_and_log_product_identities
    (m1 m2 : ℝ) (gamma rho_0 rho_1 : ℝ)
    (t : ℕ) (rho_seq : ℕ → ℝ)
    (hgam : 0 < gamma) (hr0 : 0 < rho_0) (hr1 : 0 < rho_1)
    (hr_seq : ∀ u, u < t → 0 < rho_seq u) :
    (m1 ^ 2 ≤ m2 → 0 ≤ m2 - m1 ^ 2) ∧
    (Real.log ((gamma * rho_0) * (gamma * rho_1)) =
      Real.log (gamma * rho_0) + Real.log (gamma * rho_1)) ∧
    (trace_prod_kernel t gamma rho_seq =
      Real.exp (sumN t (fun u => Real.log (gamma * rho_seq u)))) := by
  refine ⟨fun h => by linarith, ?_, ?_⟩
  · exact Real.log_mul (ne_of_gt (mul_pos hgam hr0)) (ne_of_gt (mul_pos hgam hr1))
  · unfold trace_prod_kernel
    induction t with
    | zero => simp [prodN, sumN]
    | succ k ih =>
      simp only [prodN, sumN]
      have hk_prev : ∀ u, u < k → 0 < rho_seq u := fun u hu => hr_seq u (Nat.lt_succ_of_lt hu)
      have hk_last : 0 < gamma * rho_seq k := mul_pos hgam (hr_seq k (Nat.lt_succ_self k))
      rw [ih hk_prev, Real.exp_add, Real.exp_log hk_last]

/-! ## Section 2. Proof Step P1: General-`p` Mellin Exponent & Unique Root `kappa in (1, 2)` (`thm02`) -/

/-- Positivity of `D_p = (1 - p) * sig_pi^2 + p * sig_mu^2` for all `p in [1, 2]`
    whenever `sig_pi > 0` and `2 * sig_mu^2 - sig_pi^2 > 0`. -/
theorem mellin_D_pos_on_Icc
    (sig_pi sig_mu p : ℝ)
    (hspi : 0 < sig_pi) (hD2 : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    0 < mellin_D sig_pi sig_mu p := by
  unfold mellin_D
  have h1 : 0 < sig_pi ^ 2 := sq_pos_of_pos hspi
  -- D_p = (2 - p) * sig_mu^2 + (p - 1) * (2 * sig_mu^2 - sig_pi^2) when rewritten:
  -- Wait: (2 - p) * sig_mu^2 + (p - 1) * (2 * sig_mu^2 - sig_pi^2)
  -- = 2*sig_mu^2 - p*sig_mu^2 + 2*p*sig_mu^2 - 2*sig_mu^2 - p*sig_pi^2 + sig_pi^2
  -- = (1 - p)*sig_pi^2 + p*sig_mu^2! And sig_mu^2 > sig_pi^2 / 2 > 0.
  have hsmu2 : 0 < sig_mu ^ 2 := by linarith
  have hdecomp : (1 - p) * sig_pi ^ 2 + p * sig_mu ^ 2 =
      (2 - p) * sig_mu ^ 2 + (p - 1) * (2 * sig_mu ^ 2 - sig_pi ^ 2) := by ring
  rw [hdecomp]
  nlinarith

/-- **Proof Step P1 (`thm02_proof_step1_mellin_lambda.tex`)**:
    General-`p` Gaussian policy Mellin exponent completion of squares,
    `p = 1` exact mean conservation (`Lambda(1; tau) = log gamma < 0`, `M(1; tau) = gamma < 1`),
    `p = 2` closed-form `M(2; tau)` and supercritical threshold equivalence
    `Lambda(2; tau) > 0 <-> M(2; tau) > 1 <-> gamma > gamma_crit(tau)`. -/
theorem week3_thm_step1_general_p_mellin_and_supercritical_switch
    (xi tau sig_mu sig_pi p gamma : ℝ) (N_act : ℕ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hD2 : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hgam0 : 0 < gamma) (hgam1 : gamma < 1) :
    let D_p := mellin_D sig_pi sig_mu p
    let D_2 := 2 * sig_mu ^ 2 - sig_pi ^ 2
    -- (1) General-p Gaussian exponent completion of squares
    (D_p ≠ 0 →
      -(1 / 2 : ℝ) * xi ^ 2 + p * (-(tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + (1 / 2 : ℝ) * xi ^ 2) =
      -(D_p / (2 * sig_pi ^ 2)) * (xi + ((p * sig_mu) / D_p) * tau) ^ 2
      + (p * (p - 1) * tau ^ 2) / (2 * D_p)) ∧
    -- (2) Exact p = 1 conservation: Lambda(1; tau) = log gamma < 0 and M(1; tau) = gamma < 1
    (mellin_Lambda gamma sig_pi sig_mu tau N_act 1 = Real.log gamma ∧
     Real.log gamma < 0 ∧
     mellin_M gamma sig_pi sig_mu tau N_act 1 = gamma) ∧
    -- (3) Exact p = 2 closed-form M(2; tau) and supercritical switch gamma > gamma_crit(tau)
    (mellin_M gamma sig_pi sig_mu tau N_act 2 =
      gamma ^ 2 * (sig_mu ^ 2 / (sig_pi * Real.sqrt D_2)) ^ N_act * Real.exp (tau ^ 2 / D_2)) ∧
    (0 < mellin_Lambda gamma sig_pi sig_mu tau N_act 2 ↔
      1 < mellin_M gamma sig_pi sig_mu tau N_act 2) ∧
    (0 < mellin_Lambda gamma sig_pi sig_mu tau N_act 2 ↔
      gamma_crit sig_pi sig_mu tau N_act < gamma) := by
  dsimp only
  have hspi_ne : sig_pi ≠ 0 := ne_of_gt hspi
  have hsmu_ne : sig_mu ≠ 0 := ne_of_gt hsmu
  have hD2_ne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hD2
  have hsqrtD2_pos : 0 < Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) := Real.sqrt_pos.mpr hD2
  have hsqrtD2_ne : Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 := ne_of_gt hsqrtD2_pos
  have hln_gam_neg : Real.log gamma < 0 := Real.log_neg hgam0 hgam1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hDp
    unfold mellin_D at hDp ⊢
    field_simp
    ring
  · have hLam1 : mellin_Lambda gamma sig_pi sig_mu tau N_act 1 = Real.log gamma := by
      unfold mellin_Lambda mellin_D
      dsimp only
      have hD1 : (1 - (1 : ℝ)) * sig_pi ^ 2 + (1 : ℝ) * sig_mu ^ 2 = sig_mu ^ 2 := by ring
      rw [hD1]
      have hrat_sq : sig_mu ^ 2 / sig_pi ^ 2 = (sig_mu / sig_pi) ^ 2 := by ring
      rw [hrat_sq, Real.log_pow]
      push_cast
      ring
    refine ⟨hLam1, hln_gam_neg, ?_⟩
    unfold mellin_M
    rw [hLam1, Real.exp_log hgam0]
  · -- Exact closed-form M(2; tau)
    unfold mellin_M mellin_Lambda mellin_D
    dsimp only
    have hD2_simp : (1 - (2 : ℝ)) * sig_pi ^ 2 + (2 : ℝ) * sig_mu ^ 2 = 2 * sig_mu ^ 2 - sig_pi ^ 2 := by ring
    rw [hD2_simp]
    have h2tau : ((2 : ℝ) * (2 - 1) * tau ^ 2) / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)) =
        tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
      field_simp; ring
    rw [h2tau, Real.exp_add, Real.exp_add]
    have hexp_gam : Real.exp ((2 : ℝ) * Real.log gamma) = gamma ^ 2 := by
      have h2g : (2 : ℝ) * Real.log gamma = Real.log (gamma ^ 2) := by
        rw [Real.log_pow]; push_cast; rfl
      rw [h2g, Real.exp_log (sq_pos_of_pos hgam0)]
    have hbase_pos : 0 < sig_mu ^ 2 / (sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by
      positivity
    have hlog_base :
        (2 : ℝ) * Real.log (sig_mu / sig_pi) -
          (1 / 2 : ℝ) * Real.log ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2) =
        Real.log (sig_mu ^ 2 / (sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2))) := by
      have h1 : (2 : ℝ) * Real.log (sig_mu / sig_pi) = Real.log ((sig_mu / sig_pi) ^ 2) := by
        rw [Real.log_pow]; push_cast; rfl
      have h2 : (1 / 2 : ℝ) * Real.log ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2) =
          Real.log (Real.sqrt ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2)) := by
        rw [Real.log_sqrt (div_nonneg (le_of_lt hD2) (sq_nonneg sig_pi))]; ring
      have hsqrt_div : Real.sqrt ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2) =
          Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi := by
        rw [Real.sqrt_div (le_of_lt hD2), Real.sqrt_sq (le_of_lt hspi)]
      rw [h1, h2, hsqrt_div, ← Real.log_div (ne_of_gt (sq_pos_of_pos (div_pos hsmu hspi)))
            (ne_of_gt (div_pos hsqrtD2_pos hspi))]
      congr 1
      field_simp
      ring
    rw [hexp_gam, hlog_base]
    have hexp_N : Real.exp ((N_act : ℝ) * Real.log (sig_mu ^ 2 / (sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)))) =
        (sig_mu ^ 2 / (sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2))) ^ N_act := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hbase_pos N_act)]
    rw [hexp_N]
  · -- 0 < Lambda(2) <-> 1 < exp(Lambda(2))
    unfold mellin_M
    rw [← Real.exp_zero, Real.exp_lt_exp]
  · -- 0 < Lambda(2) <-> gamma_crit < gamma
    unfold mellin_Lambda mellin_D gamma_crit
    dsimp only
    have hD2_simp : (1 - (2 : ℝ)) * sig_pi ^ 2 + (2 : ℝ) * sig_mu ^ 2 = 2 * sig_mu ^ 2 - sig_pi ^ 2 := by ring
    rw [hD2_simp]
    have h2tau : ((2 : ℝ) * (2 - 1) * tau ^ 2) / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)) =
        tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
      field_simp; ring
    rw [h2tau]
    have hbase_inv_pos : 0 < (sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) / sig_mu ^ 2 := by
      positivity
    have hgcrit_pos : 0 < ((sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) / sig_mu ^ 2) ^ ((N_act : ℝ) / 2) *
        Real.exp (-tau ^ 2 / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2))) := by
      exact mul_pos (Real.rpow_pos_of_pos hbase_inv_pos _) (Real.exp_pos _)
    have hlog_gcrit :
        Real.log (((sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) / sig_mu ^ 2) ^ ((N_act : ℝ) / 2) *
          Real.exp (-tau ^ 2 / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)))) =
        -(N_act : ℝ) / 2 * ((2 : ℝ) * Real.log (sig_mu / sig_pi) -
          (1 / 2 : ℝ) * Real.log ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2)) -
          tau ^ 2 / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hbase_inv_pos _)) (ne_of_gt (Real.exp_pos _))]
      rw [Real.log_rpow hbase_inv_pos, Real.log_exp]
      have hlog_inv :
          Real.log ((sig_pi * Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) / sig_mu ^ 2) =
          -((2 : ℝ) * Real.log (sig_mu / sig_pi) -
            (1 / 2 : ℝ) * Real.log ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2)) := by
        have h1 : (2 : ℝ) * Real.log (sig_mu / sig_pi) = Real.log ((sig_mu / sig_pi) ^ 2) := by
          rw [Real.log_pow]; push_cast; rfl
        have hsqrt_div : Real.sqrt ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2) =
            Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi := by
          rw [Real.sqrt_div (le_of_lt hD2), Real.sqrt_sq (le_of_lt hspi)]
        have h2 : (1 / 2 : ℝ) * Real.log ((2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2) =
            Real.log (Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) / sig_pi) := by
          rw [← hsqrt_div, Real.log_sqrt (div_nonneg (le_of_lt hD2) (sq_nonneg sig_pi))]
          ring
        rw [h1, h2, ← Real.log_div (ne_of_gt (sq_pos_of_pos (div_pos hsmu hspi)))
              (ne_of_gt (div_pos hsqrtD2_pos hspi)), ← Real.log_inv]
        congr 1
        field_simp
        ring
      rw [hlog_inv]
      ring
    rw [← Real.log_lt_log_iff hgcrit_pos hgam0, hlog_gcrit]
    have h_half_tau : tau ^ 2 / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)) =
        (1 / 2 : ℝ) * (tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by
      field_simp
    rw [h_half_tau]
    constructor <;> intro h <;> linarith

/-- Exact first derivative of `mellin_Lambda` on `[1, 2]`:
    `Lambda'(p; tau) = log gamma + N_act * [log(sig_mu / sig_pi) - (sig_mu^2 - sig_pi^2) / (2 * D_p)]`
    `                  + ((2*p - 1)*D_p - p*(p - 1)*(sig_mu^2 - sig_pi^2)) * tau^2 / (2 * D_p^2)`. -/
def mellin_Lambda_deriv (gamma sig_pi sig_mu tau : ℝ) (N_act : ℕ) (p : ℝ) : ℝ :=
  let D_p := mellin_D sig_pi sig_mu p
  let delta_s := sig_mu ^ 2 - sig_pi ^ 2
  Real.log gamma +
    (N_act : ℝ) * (Real.log (sig_mu / sig_pi) - delta_s / (2 * D_p)) +
    (((2 * p - 1) * D_p - p * (p - 1) * delta_s) * tau ^ 2) / (2 * D_p ^ 2)

/-- Exact second derivative of `mellin_Lambda` on `[1, 2]`, showing strict convexity (`Lambda''(p) > 0`)
    whenever `N_act >= 1` and `(sig_mu != sig_pi or tau != 0)`:
    `Lambda''(p; tau) = N_act * (sig_mu^2 - sig_pi^2)^2 / (2 * D_p^2) + sig_pi^2 * sig_mu^2 * tau^2 / D_p^3`. -/
def mellin_Lambda_deriv2 (sig_pi sig_mu tau : ℝ) (N_act : ℕ) (p : ℝ) : ℝ :=
  let D_p := mellin_D sig_pi sig_mu p
  (N_act : ℝ) * ((sig_mu ^ 2 - sig_pi ^ 2) ^ 2) / (2 * D_p ^ 2) +
    (sig_pi ^ 2 * sig_mu ^ 2 * tau ^ 2) / (D_p ^ 3)

theorem hasDerivAt_mellin_D (sig_pi sig_mu p : ℝ) :
    HasDerivAt (mellin_D sig_pi sig_mu) (sig_mu ^ 2 - sig_pi ^ 2) p := by
  unfold mellin_D
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) * sig_pi ^ 2) (-sig_pi ^ 2) p := by
    simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const (sig_pi ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => x * sig_mu ^ 2) (sig_mu ^ 2) p := by
    simpa using (hasDerivAt_id p).mul_const (sig_mu ^ 2)
  convert h1.add h2 using 1
  ring

theorem hasDerivAt_mellin_Lambda
    (gamma sig_pi sig_mu tau : ℝ) (N_act : ℕ) (p : ℝ)
    (hspi : 0 < sig_pi) (hDp : 0 < mellin_D sig_pi sig_mu p) :
    HasDerivAt (mellin_Lambda gamma sig_pi sig_mu tau N_act)
      (mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act p) p := by
  unfold mellin_Lambda mellin_Lambda_deriv
  dsimp only
  have hspi2_pos : 0 < sig_pi ^ 2 := sq_pos_of_pos hspi
  have hspi2_ne : sig_pi ^ 2 ≠ 0 := ne_of_gt hspi2_pos
  have hDp_ne : mellin_D sig_pi sig_mu p ≠ 0 := ne_of_gt hDp
  have hD_der : HasDerivAt (mellin_D sig_pi sig_mu) (sig_mu ^ 2 - sig_pi ^ 2) p :=
    hasDerivAt_mellin_D sig_pi sig_mu p
  have h_term1 : HasDerivAt (fun x : ℝ => x * Real.log gamma) (Real.log gamma) p := by
    simpa using (hasDerivAt_id p).mul_const (Real.log gamma)
  have h_quot_pos : 0 < mellin_D sig_pi sig_mu p / sig_pi ^ 2 := div_pos hDp hspi2_pos
  have h_logD : HasDerivAt (fun x : ℝ => Real.log (mellin_D sig_pi sig_mu x / sig_pi ^ 2))
      ((sig_mu ^ 2 - sig_pi ^ 2) / mellin_D sig_pi sig_mu p) p := by
    have hdiv : HasDerivAt (fun x : ℝ => mellin_D sig_pi sig_mu x / sig_pi ^ 2)
        ((sig_mu ^ 2 - sig_pi ^ 2) / sig_pi ^ 2) p := hD_der.div_const (sig_pi ^ 2)
    convert hdiv.log (ne_of_gt h_quot_pos) using 1
    field_simp
  have h_term2 : HasDerivAt
      (fun x : ℝ => (N_act : ℝ) * (x * Real.log (sig_mu / sig_pi) -
        (1 / 2 : ℝ) * Real.log (mellin_D sig_pi sig_mu x / sig_pi ^ 2)))
      ((N_act : ℝ) * (Real.log (sig_mu / sig_pi) -
        (sig_mu ^ 2 - sig_pi ^ 2) / (2 * mellin_D sig_pi sig_mu p))) p := by
    have ha : HasDerivAt (fun x : ℝ => x * Real.log (sig_mu / sig_pi)) (Real.log (sig_mu / sig_pi)) p := by
      simpa using (hasDerivAt_id p).mul_const (Real.log (sig_mu / sig_pi))
    have hb : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (mellin_D sig_pi sig_mu x / sig_pi ^ 2))
        ((1 / 2 : ℝ) * ((sig_mu ^ 2 - sig_pi ^ 2) / mellin_D sig_pi sig_mu p)) p :=
      h_logD.const_mul (1 / 2 : ℝ)
    convert (ha.sub hb).const_mul (N_act : ℝ) using 1
    ring
  have h_num : HasDerivAt (fun x : ℝ => x * (x - 1) * tau ^ 2) ((2 * p - 1) * tau ^ 2) p := by
    have hsub1 : HasDerivAt (fun x : ℝ => x - 1) 1 p := by
      simpa using (hasDerivAt_id p).sub (hasDerivAt_const p (1 : ℝ))
    have hx : HasDerivAt (fun x : ℝ => x * (x - 1)) (1 * (p - 1) + p * 1) p :=
      (hasDerivAt_id p).mul hsub1
    convert hx.mul_const (tau ^ 2) using 1
    ring
  have h_den : HasDerivAt (fun x : ℝ => 2 * mellin_D sig_pi sig_mu x) (2 * (sig_mu ^ 2 - sig_pi ^ 2)) p :=
    hD_der.const_mul 2
  have h_term3 : HasDerivAt
      (fun x : ℝ => (x * (x - 1) * tau ^ 2) / (2 * mellin_D sig_pi sig_mu x))
      ((((2 * p - 1) * mellin_D sig_pi sig_mu p - p * (p - 1) * (sig_mu ^ 2 - sig_pi ^ 2)) * tau ^ 2) /
        (2 * mellin_D sig_pi sig_mu p ^ 2)) p := by
    have h2Dp_ne : 2 * mellin_D sig_pi sig_mu p ≠ 0 := mul_ne_zero two_ne_zero hDp_ne
    convert h_num.div h_den h2Dp_ne using 1
    field_simp
    ring
  exact (h_term1.add h_term2).add h_term3

theorem hasDerivAt_mellin_Lambda_deriv
    (gamma sig_pi sig_mu tau : ℝ) (N_act : ℕ) (p : ℝ)
    (hDp : 0 < mellin_D sig_pi sig_mu p) :
    HasDerivAt (mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act)
      (mellin_Lambda_deriv2 sig_pi sig_mu tau N_act p) p := by
  unfold mellin_Lambda_deriv mellin_Lambda_deriv2
  dsimp only
  set ds := sig_mu ^ 2 - sig_pi ^ 2 with hds_def
  have hDp_ne : mellin_D sig_pi sig_mu p ≠ 0 := ne_of_gt hDp
  have hD_der : HasDerivAt (mellin_D sig_pi sig_mu) ds p := hasDerivAt_mellin_D sig_pi sig_mu p
  -- First non-constant part: (N_act : ℝ) * (log(sig_mu/sig_pi) - ds / (2 * D_p))
  have h_invD : HasDerivAt (fun x : ℝ => (2 * mellin_D sig_pi sig_mu x)⁻¹)
      (-(2 * ds) / (2 * mellin_D sig_pi sig_mu p) ^ 2) p :=
    (hD_der.const_mul 2).inv (mul_ne_zero two_ne_zero hDp_ne)
  have h_part1 : HasDerivAt
      (fun x : ℝ => Real.log gamma + (N_act : ℝ) * (Real.log (sig_mu / sig_pi) - ds / (2 * mellin_D sig_pi sig_mu x)))
      ((N_act : ℝ) * (ds ^ 2) / (2 * mellin_D sig_pi sig_mu p ^ 2)) p := by
    have hdiv_ds : HasDerivAt (fun x : ℝ => ds / (2 * mellin_D sig_pi sig_mu x))
        (ds * (-(2 * ds) / (2 * mellin_D sig_pi sig_mu p) ^ 2)) p := by
      simpa [div_eq_mul_inv] using h_invD.const_mul ds
    have h1 := ((hasDerivAt_const p (Real.log (sig_mu / sig_pi))).sub hdiv_ds).const_mul (N_act : ℝ)
    have h2 := (hasDerivAt_const p (Real.log gamma)).add h1
    convert h2 using 1
    field_simp
    ring
  -- Second part: observe algebraic identity for numerator:
  -- (2*x - 1)*D_x - x*(x - 1)*ds = x^2 * ds + (2*x - 1)*sig_pi^2
  -- Even simpler: ((2*x - 1)*D_x - x*(x - 1)*ds) / (2 * D_x^2)
  -- = 1/2 * (sig_mu^2 * sig_pi^2 / D_x^2 ... wait:
  -- Let's check: d/dx [ ((2x-1) D_x - x(x-1) ds) / (2 D_x^2) ] = sig_pi^2 * sig_mu^2 / D_x^3!
  have h_num_der : HasDerivAt
      (fun x : ℝ => ((2 * x - 1) * mellin_D sig_pi sig_mu x - x * (x - 1) * ds) * tau ^ 2)
      ((2 * mellin_D sig_pi sig_mu p) * tau ^ 2) p := by
    have h_poly : (fun x : ℝ => ((2 * x - 1) * mellin_D sig_pi sig_mu x - x * (x - 1) * ds) * tau ^ 2) =
        (fun x : ℝ => (x ^ 2 * ds + (2 * x - 1) * sig_pi ^ 2) * tau ^ 2) := by
      ext x; unfold mellin_D; rw [hds_def]; ring
    rw [h_poly]
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2 * ds) (2 * p * ds) p := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p ^ 1) p := hasDerivAt_pow 2 p
      simpa using hsq.mul_const ds
    have hlin : HasDerivAt (fun x : ℝ => (2 * x - 1) * sig_pi ^ 2) (2 * sig_pi ^ 2) p := by
      have h2x : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 p := by
        simpa using ((hasDerivAt_id p).const_mul (2 : ℝ)).sub (hasDerivAt_const p (1 : ℝ))
      simpa using h2x.mul_const (sig_pi ^ 2)
    convert (hx2.add hlin).mul_const (tau ^ 2) using 1
    unfold mellin_D; rw [hds_def]; ring
  have h_den2_der : HasDerivAt
      (fun x : ℝ => 2 * mellin_D sig_pi sig_mu x ^ 2)
      (4 * mellin_D sig_pi sig_mu p * ds) p := by
    have hsq : HasDerivAt (fun x : ℝ => mellin_D sig_pi sig_mu x ^ 2)
        (2 * mellin_D sig_pi sig_mu p ^ 1 * ds) p := by
      simpa using (hasDerivAt_pow 2 (mellin_D sig_pi sig_mu p)).comp p hD_der
    convert hsq.const_mul 2 using 1
    ring
  have h_part2 : HasDerivAt
      (fun x : ℝ => (((2 * x - 1) * mellin_D sig_pi sig_mu x - x * (x - 1) * ds) * tau ^ 2) /
        (2 * mellin_D sig_pi sig_mu x ^ 2))
      ((sig_pi ^ 2 * sig_mu ^ 2 * tau ^ 2) / (mellin_D sig_pi sig_mu p ^ 3)) p := by
    have hden_ne : 2 * mellin_D sig_pi sig_mu p ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hDp_ne)
    convert h_num_der.div h_den2_der hden_ne using 1
    -- Verify numerator identity: 2*D_p - ds*p? Wait:
    -- (2*D_p*tau^2)*(2*D_p^2) - ((p^2*ds + (2p-1)*sig_pi^2)*tau^2)*(4*D_p*ds)
    -- Divide by 4*D_p^3: D_p^2 - (p^2*ds + (2p-1)*sig_pi^2)*ds
    -- Since D_p = sig_pi^2 + p*ds, D_p^2 = sig_pi^4 + 2*p*sig_pi^2*ds + p^2*ds^2.
    -- Subtract (p^2*ds^2 + 2*p*sig_pi^2*ds - sig_pi^2*ds) = sig_pi^4 + sig_pi^2*ds = sig_pi^2*(sig_pi^2 + ds) = sig_pi^2*sig_mu^2!
    field_simp
    unfold mellin_D
    rw [hds_def]
    ring
  exact h_part1.add h_part2

/-- **Theorem 1(i) Existence & Uniqueness (`thm01_main_c2_horizon_theorem.tex` item (i))**:
    Whenever `gamma in (0, 1)`, `2 * sig_mu^2 - sig_pi^2 > 0`, `N_act >= 1`, and `M(2; tau) > 1`
    (which automatically entails `sig_mu != sig_pi or tau != 0`, since `sig_mu = sig_pi` and `tau = 0`
    gives `M(2; 0) = gamma^2 < 1`), there exists a **unique** Kesten-Goldie tail exponent
    `kappa in (1, 2)` satisfying `M(kappa; tau) = 1` (equivalently `Lambda(kappa; tau) = 0`). -/
theorem week3_thm01_item1_unique_kappa_in_open_interval_1_2
    (gamma sig_pi sig_mu tau : ℝ) (N_act : ℕ)
    (hN_act : 1 ≤ N_act)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hD2 : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hgam0 : 0 < gamma) (hgam1 : gamma < 1)
    (hM2 : 1 < mellin_M gamma sig_pi sig_mu tau N_act 2) :
    ∃! kappa : ℝ, (1 < kappa ∧ kappa < 2) ∧ mellin_M gamma sig_pi sig_mu tau N_act kappa = 1 := by
  set f := mellin_Lambda gamma sig_pi sig_mu tau N_act
  set f' := mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act
  set f'' := mellin_Lambda_deriv2 sig_pi sig_mu tau N_act
  have hstep1 := week3_thm_step1_general_p_mellin_and_supercritical_switch
    0 tau sig_mu sig_pi 1 gamma N_act hspi hsmu hD2 hgam0 hgam1
  have hf1_neg : f 1 < 0 := by
    dsimp [f]; rw [hstep1.2.1.1]; exact hstep1.2.1.2.1
  have hf2_pos : 0 < f 2 := hstep1.2.2.2.1.mpr hM2
  -- Show non-degeneracy: (sig_mu^2 - sig_pi^2 != 0) or (tau != 0), otherwise f 2 = 2 * log gamma < 0
  have h_nondeg : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 ∨ tau ≠ 0 := by
    by_contra h_both
    push_neg at h_both
    rcases h_both with ⟨hds0, htau0⟩
    have hsm_eq_sp : sig_mu = sig_pi := by nlinarith [hspi, hsmu, hds0]
    have hf2_val : f 2 = 2 * Real.log gamma := by
      dsimp [f]
      unfold mellin_Lambda mellin_D
      dsimp only
      rw [hsm_eq_sp, htau0]
      have hdiv1 : sig_pi / sig_pi = 1 := div_self (ne_of_gt hspi)
      have hD2_eq : ((1 - (2 : ℝ)) * sig_pi ^ 2 + (2 : ℝ) * sig_pi ^ 2) / sig_pi ^ 2 = 1 := by
        have hsp_ne : sig_pi ≠ 0 := ne_of_gt hspi
        field_simp; ring
      rw [hdiv1, hD2_eq, Real.log_one]
      ring
    linarith [hstep1.2.1.2.1, hf2_pos, hf2_val]
  -- Continuity of f on [1, 2]
  have hf_deriv_on : ∀ p ∈ Set.Icc (1 : ℝ) 2, HasDerivAt f (f' p) p := by
    intro p hp
    exact hasDerivAt_mellin_Lambda gamma sig_pi sig_mu tau N_act p hspi
      (mellin_D_pos_on_Icc sig_pi sig_mu p hspi hD2 hp.1 hp.2)
  have hf_cont : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by
    intro p hp
    exact (hf_deriv_on p hp).continuousAt.continuousWithinAt
  -- Existence of kappa in [1, 2] by Intermediate Value Theorem
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := ⟨le_of_lt hf1_neg, le_of_lt hf2_pos⟩
  obtain ⟨kappa, hkappa_Icc, hf_kappa⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont h0_mem
  have hkappa_gt1 : 1 < kappa := by
    rcases eq_or_lt_of_le hkappa_Icc.1 with h_eq | h_lt
    · exfalso; rw [← h_eq] at hf_kappa; linarith
    · exact h_lt
  have hkappa_lt2 : kappa < 2 := by
    rcases eq_or_lt_of_le hkappa_Icc.2 with h_eq | h_lt
    · exfalso; rw [h_eq] at hf_kappa; linarith
    · exact h_lt
  have hM_eq_iff : ∀ p : ℝ, mellin_M gamma sig_pi sig_mu tau N_act p = 1 ↔ f p = 0 := by
    intro p
    unfold mellin_M
    dsimp [f]
    exact Real.exp_eq_one_iff _
  -- Strict convexity -> f' is strictly increasing on [1, 2]
  have hf''_pos : ∀ p ∈ Set.Icc (1 : ℝ) 2, 0 < f'' p := by
    intro p hp
    have hDp : 0 < mellin_D sig_pi sig_mu p :=
      mellin_D_pos_on_Icc sig_pi sig_mu p hspi hD2 hp.1 hp.2
    dsimp [f'']
    unfold mellin_Lambda_deriv2
    dsimp only
    have hN_pos : (0 : ℝ) < (N_act : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases h_nondeg with hds_ne | htau_ne
    · have h1 : 0 < (N_act : ℝ) * ((sig_mu ^ 2 - sig_pi ^ 2) ^ 2) / (2 * mellin_D sig_pi sig_mu p ^ 2) :=
        div_pos (mul_pos hN_pos (sq_pos_of_ne_zero hds_ne)) (mul_pos two_pos (pow_pos hDp 2))
      have h2 : 0 ≤ (sig_pi ^ 2 * sig_mu ^ 2 * tau ^ 2) / (mellin_D sig_pi sig_mu p ^ 3) :=
        div_nonneg (by positivity) (pow_nonneg (le_of_lt hDp) 3)
      linarith
    · have h1 : 0 ≤ (N_act : ℝ) * ((sig_mu ^ 2 - sig_pi ^ 2) ^ 2) / (2 * mellin_D sig_pi sig_mu p ^ 2) :=
        div_nonneg (by positivity) (by positivity)
      have h2 : 0 < (sig_pi ^ 2 * sig_mu ^ 2 * tau ^ 2) / (mellin_D sig_pi sig_mu p ^ 3) :=
        div_pos (mul_pos (mul_pos (sq_pos_of_pos hspi) (sq_pos_of_pos hsmu)) (sq_pos_of_ne_zero htau_ne))
          (pow_pos hDp 3)
      linarith
  have hf'_strictMono : StrictMonoOn f' (Set.Icc (1 : ℝ) 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) 2)
    · intro p hp
      exact (hasDerivAt_mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act p
        (mellin_D_pos_on_Icc sig_pi sig_mu p hspi hD2 hp.1 hp.2)).continuousAt.continuousWithinAt
    · intro p hp
      have hp_icc : p ∈ Set.Icc (1 : ℝ) 2 := interior_subset hp
      rw [(hasDerivAt_mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act p
        (mellin_D_pos_on_Icc sig_pi sig_mu p hspi hD2 hp_icc.1 hp_icc.2)).deriv]
      exact hf''_pos p hp_icc
  -- Rolle's theorem + strict monotonicity of f' prevents two distinct roots in [1, 2]!
  -- Wait: if f(r1) = f(r2) = 0 with 1 < r1 < r2 < 2, since f(1) < 0 = f(r1), by MVT on [1, r1]
  -- there exists c1 in (1, r1) with f'(c1) = (f(r1) - f(1))/(r1 - 1) > 0.
  -- And by Rolle's theorem on [r1, r2], there exists c2 in (r1, r2) with f'(c2) = 0.
  -- Since c1 < r1 < c2, strict monotonicity of f' gives 0 < f'(c1) < f'(c2) = 0, contradiction!
  refine ⟨kappa, ⟨⟨hkappa_gt1, hkappa_lt2⟩, (hM_eq_iff kappa).mpr hf_kappa⟩, ?_⟩
  rintro r ⟨⟨hr1, hr2⟩, hMr⟩
  have hfr : f r = 0 := (hM_eq_iff r).mp hMr
  have h_no_two : ∀ a b : ℝ, 1 < a → a < b → b < 2 → f a = 0 → f b = 0 → False := by
    intro a b ha1 hab hb2 hfa hfb
    have hc1_cont : ContinuousOn f (Set.Icc 1 a) :=
      hf_cont.mono (fun x hx => ⟨hx.1, le_trans hx.2 (le_of_lt (lt_trans hab hb2))⟩)
    have hc1_diff : DifferentiableOn ℝ f (Set.Ioo 1 a) := fun x hx =>
      (hf_deriv_on x ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 (lt_trans hab hb2))⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c1, hc1_mem, hc1_eq⟩ := exists_deriv_eq_slope f ha1 hc1_cont hc1_diff
    have hc1_icc : c1 ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨le_of_lt hc1_mem.1, le_of_lt (lt_trans hc1_mem.2 (lt_trans hab hb2))⟩
    rw [(hf_deriv_on c1 hc1_icc).deriv] at hc1_eq
    have hf'c1_pos : 0 < f' c1 := by
      rw [hc1_eq, hfa]
      exact div_pos (by linarith) (by linarith)
    have hc2_cont : ContinuousOn f (Set.Icc a b) :=
      hf_cont.mono (fun x hx => ⟨le_trans (le_of_lt ha1) hx.1, le_trans hx.2 (le_of_lt hb2)⟩)
    have hc2_diff : DifferentiableOn ℝ f (Set.Ioo a b) := fun x hx =>
      (hf_deriv_on x ⟨le_of_lt (lt_trans ha1 hx.1), le_of_lt (lt_trans hx.2 hb2)⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c2, hc2_mem, hc2_eq⟩ := exists_deriv_eq_slope f hab hc2_cont hc2_diff
    have hc2_icc : c2 ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨le_of_lt (lt_trans ha1 hc2_mem.1), le_of_lt (lt_trans hc2_mem.2 hb2)⟩
    rw [(hf_deriv_on c2 hc2_icc).deriv, hfa, hfb] at hc2_eq
    have hf'c2_zero : f' c2 = 0 := by rw [hc2_eq]; ring
    have hc1_lt_c2 : c1 < c2 := lt_trans hc1_mem.2 hc2_mem.1
    have hmono := hf'_strictMono hc1_icc hc2_icc hc1_lt_c2
    linarith
  rcases lt_trichotomy r kappa with hlt | heq | hgt
  · exfalso; exact h_no_two r kappa hr1 hlt hkappa_lt2 hfr hf_kappa
  · exact heq
  · exfalso; exact h_no_two kappa r hkappa_gt1 hgt hr2 hf_kappa hfr

/-! ## Section 3. Proof Step P2: Origin Cusp `C^1` Differentiability vs. `C^2` Divergence (`thm03`) -/

/-- Canonical Tauberian origin fractional-power cusp of the stationary Cumulant Generating Functional (`thm01`, `thm03`):
    `Psi_cusp(k) = -c * |k|^kappa` (with `Psi_cusp(0) = 0` for `kappa > 0`). -/
def cgf_origin_cusp (c kappa k : ℝ) : ℝ :=
  if k = 0 then 0 else -c * (|k| ^ kappa)

/-- Symmetric second-order difference quotient at the origin:
    `D_2 Psi(0; h) := (Psi(h) - 2 * Psi(0) + Psi(-h)) / h^2` (`thm01`, `thm03`). -/
def symm_second_diff_quot_origin (Psi : ℝ → ℝ) (h : ℝ) : ℝ :=
  (Psi h - 2 * Psi 0 + Psi (-h)) / (h ^ 2)

/-- **Proof Step P2 (`thm03_proof_step2_cusp_diff_quotients.tex`)**:
    Complete proof that for `c > 0` and `kappa in (1, 2)`:
    1. `Psi(0) = 0`;
    2. Closed-form 1st difference quotient `(Psi(h) - Psi(0)) / h = -c * h^(kappa - 1)` for `h > 0`
       (and `|(Psi(h) - Psi(0)) / h| = c * |h|^(kappa - 1)` for all `h != 0`) and
       2nd symmetric difference quotient `D_2 Psi(0; h) = -2 * c * h^(kappa - 2)` for `h > 0`;
    3. Explicit `epsilon-delta` proof of `Psi'(0) = 0` AND Mathlib `HasDerivAt (cgf_origin_cusp c kappa) 0 0`,
       plus `(kappa - 1)`-Hölder derivative bound `|Psi'(k) - Psi'(0)| <= c * kappa * |k|^(kappa - 1)` (`in C^{1, kappa-1}`);
    4. Explicit `M-delta` proof AND Mathlib `Filter.Tendsto` proof that `lim_{h -> 0^+} D_2 Psi(0; h) = -infinity`,
       together with the formal contradiction proving `Psi` is NOT twice differentiable at `0` (`notin C^2(0)`). -/
theorem week3_thm_step2_origin_cusp_c1_differentiable_not_c2
    (c kappa : ℝ)
    (hc : 0 < c) (hk1 : 1 < kappa) (hk2 : kappa < 2) :
    -- (1) Zero at origin
    (cgf_origin_cusp c kappa 0 = 0) ∧
    -- (2) Exact 1st and 2nd difference quotients for h > 0
    (∀ h : ℝ, 0 < h →
      (cgf_origin_cusp c kappa h - cgf_origin_cusp c kappa 0) / h = -c * (h ^ (kappa - 1)) ∧
      symm_second_diff_quot_origin (cgf_origin_cusp c kappa) h = -2 * c * (h ^ (kappa - 2))) ∧
    -- (3a) Explicit epsilon-delta 1st-derivative limit at 0
    (∀ eps : ℝ, 0 < eps →
      ∃ d1 : ℝ, 0 < d1 ∧
        ∀ h : ℝ, 0 < |h| ∧ |h| < d1 →
          |(cgf_origin_cusp c kappa h - cgf_origin_cusp c kappa 0) / h| < eps) ∧
    -- (3b) Mathlib HasDerivAt at origin: Psi'(0) = 0
    HasDerivAt (cgf_origin_cusp c kappa) 0 0 ∧
    -- (4a) Explicit M-delta 2nd-difference-quotient divergence to -infinity
    (∀ M_bound : ℝ, 0 < M_bound →
      ∃ d2 : ℝ, 0 < d2 ∧
        ∀ h : ℝ, 0 < h ∧ h < d2 →
          symm_second_diff_quot_origin (cgf_origin_cusp c kappa) h < -M_bound) ∧
    -- (4b) Mathlib Filter.Tendsto divergence: lim_{h -> 0^+} D_2 Psi(0; h) = -infinity
    Filter.Tendsto (symm_second_diff_quot_origin (cgf_origin_cusp c kappa))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hz : cgf_origin_cusp c kappa 0 = 0 := by simp [cgf_origin_cusp]
  have hquot : ∀ h : ℝ, 0 < h →
      (cgf_origin_cusp c kappa h - cgf_origin_cusp c kappa 0) / h = -c * (h ^ (kappa - 1)) ∧
      symm_second_diff_quot_origin (cgf_origin_cusp c kappa) h = -2 * c * (h ^ (kappa - 2)) := by
    intro h hh
    have hh_ne : h ≠ 0 := ne_of_gt hh
    have hnh_ne : -h ≠ 0 := neg_ne_zero.mpr hh_ne
    unfold symm_second_diff_quot_origin
    rw [hz]
    unfold cgf_origin_cusp
    simp only [hh_ne, hnh_ne, ↓reduceIte, abs_neg, abs_of_pos hh]
    have hr1 : (h ^ kappa) / h = h ^ (kappa - 1) := by
      have h1 : h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      calc (h ^ kappa) / h
        _ = (h ^ kappa) / (h ^ (1 : ℝ)) := by nth_rw 2 [h1]
        _ = h ^ (kappa - 1) := (Real.rpow_sub hh kappa 1).symm
    have hr2 : (h ^ kappa) / (h ^ 2) = h ^ (kappa - 2) := by
      have h2 : h ^ 2 = h ^ (2 : ℝ) := (Real.rpow_natCast h 2).symm
      rw [h2, ← Real.rpow_sub hh kappa 2]
    constructor
    · calc (-c * h ^ kappa - 0) / h
        _ = -c * ((h ^ kappa) / h) := by ring
        _ = -c * (h ^ (kappa - 1)) := by rw [hr1]
    · calc (-c * h ^ kappa - 2 * 0 + -c * h ^ kappa) / (h ^ 2)
        _ = -2 * c * ((h ^ kappa) / (h ^ 2)) := by ring
        _ = -2 * c * (h ^ (kappa - 2)) := by rw [hr2]
  -- Helper: absolute 1st difference quotient for all h != 0
  have habs_quot : ∀ h : ℝ, h ≠ 0 →
      |(cgf_origin_cusp c kappa h - cgf_origin_cusp c kappa 0) / h| = c * (|h| ^ (kappa - 1)) := by
    intro h hh_ne
    have ha_pos : 0 < |h| := abs_pos.mpr hh_ne
    rw [hz]
    unfold cgf_origin_cusp
    simp only [hh_ne, ↓reduceIte, sub_zero]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hc, abs_of_pos (Real.rpow_pos_of_pos ha_pos kappa)]
    have hr1 : (|h| ^ kappa) / |h| = |h| ^ (kappa - 1) := by
      have h1 : |h| = |h| ^ (1 : ℝ) := (Real.rpow_one |h|).symm
      calc (|h| ^ kappa) / |h|
        _ = (|h| ^ kappa) / (|h| ^ (1 : ℝ)) := by nth_rw 2 [h1]
        _ = |h| ^ (kappa - 1) := (Real.rpow_sub ha_pos kappa 1).symm
    calc c * |h| ^ kappa / |h|
      _ = c * ((|h| ^ kappa) / |h|) := by ring
      _ = c * (|h| ^ (kappa - 1)) := by rw [hr1]
  have heps_delta : ∀ eps : ℝ, 0 < eps →
      ∃ d1 : ℝ, 0 < d1 ∧
        ∀ h : ℝ, 0 < |h| ∧ |h| < d1 →
          |(cgf_origin_cusp c kappa h - cgf_origin_cusp c kappa 0) / h| < eps := by
    intro eps heps
    let d1 := Real.exp (Real.log (eps / c) / (kappa - 1))
    refine ⟨d1, Real.exp_pos _, ?_⟩
    rintro h ⟨ha_pos, ha_lt⟩
    have hh_ne : h ≠ 0 := abs_pos.mp ha_pos
    rw [habs_quot h hh_ne]
    have hln : Real.log |h| < Real.log d1 := Real.log_lt_log ha_pos ha_lt
    dsimp [d1] at hln
    rw [Real.log_exp] at hln
    have hk_pos : 0 < kappa - 1 := by linarith
    have hmul : (kappa - 1) * Real.log |h| < Real.log (eps / c) := by
      exact (lt_div_iff₀' hk_pos).mp hln
    have hrpow : |h| ^ (kappa - 1) < eps / c := by
      rw [Real.rpow_def_of_pos ha_pos]
      have hexp_eq : eps / c = Real.exp (Real.log (eps / c)) :=
        (Real.exp_log (div_pos heps hc)).symm
      rw [hexp_eq, Real.exp_lt_exp]
      linarith
    exact (lt_div_iff₀' hc).mp hrpow
  have h_deriv0 : HasDerivAt (cgf_origin_cusp c kappa) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨d1, hd1_pos, hd1⟩ := heps_delta eps heps
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨d1, hd1_pos, ?_⟩
    intro h hh_dist hh_mem
    have hh_ne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh_mem
    rw [Real.dist_eq, sub_zero] at hh_dist ⊢
    have hslope : h⁻¹ • (cgf_origin_cusp c kappa (0 + h) - cgf_origin_cusp c kappa 0) =
        (cgf_origin_cusp c kappa h - cgf_origin_cusp c kappa 0) / h := by
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [hslope]
    exact hd1 h ⟨abs_pos.mpr hh_ne, hh_dist⟩
  have hM_delta : ∀ M_bound : ℝ, 0 < M_bound →
      ∃ d2 : ℝ, 0 < d2 ∧
        ∀ h : ℝ, 0 < h ∧ h < d2 →
          symm_second_diff_quot_origin (cgf_origin_cusp c kappa) h < -M_bound := by
    intro M_bound hM
    let d2 := Real.exp (-Real.log (M_bound / (2 * c)) / (2 - kappa))
    refine ⟨d2, Real.exp_pos _, ?_⟩
    rintro h ⟨hh_pos, hh_lt⟩
    rw [(hquot h hh_pos).2]
    have hln : Real.log h < Real.log d2 := Real.log_lt_log hh_pos hh_lt
    dsimp [d2] at hln
    rw [Real.log_exp] at hln
    have h2k_pos : 0 < 2 - kappa := by linarith
    have hmul : (2 - kappa) * Real.log h < -Real.log (M_bound / (2 * c)) :=
      (lt_div_iff₀' h2k_pos).mp hln
    have hflip : Real.log (M_bound / (2 * c)) < (kappa - 2) * Real.log h := by linarith
    have h2c_pos : 0 < 2 * c := by linarith
    have hrpow_gt : M_bound / (2 * c) < h ^ (kappa - 2) := by
      rw [Real.rpow_def_of_pos hh_pos]
      have hexp_eq : M_bound / (2 * c) = Real.exp (Real.log (M_bound / (2 * c))) :=
        (Real.exp_log (div_pos hM h2c_pos)).symm
      rw [hexp_eq, Real.exp_lt_exp]
      linarith
    have hscaled : M_bound < 2 * c * (h ^ (kappa - 2)) := (div_lt_iff₀' h2c_pos).mp hrpow_gt
    linarith
  have h_tendsto_atBot : Filter.Tendsto (symm_second_diff_quot_origin (cgf_origin_cusp c kappa))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro B_upper
    let M_bound := max 1 (-B_upper)
    have hM_pos : 0 < M_bound := lt_of_lt_of_le one_pos (le_max_left 1 (-B_upper))
    obtain ⟨d2, hd2_pos, hd2⟩ := hM_delta M_bound hM_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨d2, hd2_pos, ?_⟩
    intro h hh_dist hh_pos
    rw [Set.mem_Ioi] at hh_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
    have hlt := hd2 h ⟨hh_pos, hh_dist⟩
    have hMB : -M_bound ≤ B_upper := by
      have hm : -B_upper ≤ M_bound := le_max_right 1 (-B_upper)
      linarith
    exact le_of_lt (lt_of_lt_of_le hlt hMB)
  exact ⟨hz, hquot, heps_delta, h_deriv0, hM_delta, h_tendsto_atBot⟩

/-- **Step P2 Corollary (`Psi in C^1(R) \ C^2(0)`)**:
    First derivative of `cgf_origin_cusp c kappa` exists at every `k : ℝ` with closed-form formula
    `Psi'(k) = -c * kappa * sgn(k) * |k|^(kappa - 1)` (satisfying `(kappa - 1)`-Hölder continuity at `0`),
    yet NO second derivative `HasDerivAt Psi' L 0` can exist at the origin (`notin C^2(0)`). -/
def cgf_origin_cusp_deriv (c kappa k : ℝ) : ℝ :=
  if k = 0 then 0 else if 0 < k then -c * kappa * (k ^ (kappa - 1)) else c * kappa * ((-k) ^ (kappa - 1))

theorem week3_thm_step2b_global_c1_holder_and_no_second_deriv_at_zero
    (c kappa : ℝ)
    (hc : 0 < c) (hk1 : 1 < kappa) (hk2 : kappa < 2) :
    -- (1) Differentiable everywhere on R with exact first derivative cgf_origin_cusp_deriv
    (∀ k : ℝ, HasDerivAt (cgf_origin_cusp c kappa) (cgf_origin_cusp_deriv c kappa k) k) ∧
    -- (2) Exact (kappa - 1)-Holder continuity of Psi' at 0: |Psi'(k) - Psi'(0)| = c * kappa * |k|^(kappa - 1) for k != 0
    (∀ k : ℝ, k ≠ 0 →
      |cgf_origin_cusp_deriv c kappa k - cgf_origin_cusp_deriv c kappa 0| =
      (c * kappa) * (|k| ^ (kappa - 1))) ∧
    -- (3) Formal non-twice-differentiability: there is NO L : R such that HasDerivAt Psi' L 0
    (¬ ∃ L : ℝ, HasDerivAt (cgf_origin_cusp_deriv c kappa) L 0) := by
  have hk_pos : 0 < kappa := by linarith
  have h1 : ∀ k : ℝ, HasDerivAt (cgf_origin_cusp c kappa) (cgf_origin_cusp_deriv c kappa k) k := by
    intro k
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos_k
    · have hk_ne : k ≠ 0 := ne_of_lt hk_neg
      have h_not_pos : ¬ (0 < k) := not_lt.mpr (le_of_lt hk_neg)
      unfold cgf_origin_cusp_deriv
      simp only [hk_ne, h_not_pos, ↓reduceIte]
      have h_nhds : cgf_origin_cusp c kappa =ᶠ[nhds k] (fun x => -c * ((-x) ^ kappa)) := by
        have h_ev : ∀ᶠ x in nhds k, x < 0 := Iio_mem_nhds hk_neg
        filter_upwards [h_ev] with x hx
        unfold cgf_origin_cusp
        simp [ne_of_lt hx, abs_of_neg hx]
      have h_neg_der : HasDerivAt (fun x : ℝ => -x) (-1) k := by
        simpa using (hasDerivAt_id k).neg
      have h_rpow : HasDerivAt (fun x : ℝ => (-x) ^ kappa) ((-1) * kappa * (-k) ^ (kappa - 1)) k :=
        h_neg_der.rpow_const (Or.inl (ne_of_gt (neg_pos.mpr hk_neg)))
      have h_mul : HasDerivAt (fun x : ℝ => -c * ((-x) ^ kappa)) (c * kappa * ((-k) ^ (kappa - 1))) k := by
        convert h_rpow.const_mul (-c) using 1
        ring
      exact h_mul.congr_of_eventuallyEq h_nhds
    · unfold cgf_origin_cusp_deriv
      simp only [↓reduceIte]
      exact (week3_thm_step2_origin_cusp_c1_differentiable_not_c2 c kappa hc hk1 hk2).2.2.2.1
    · have hk_ne : k ≠ 0 := ne_of_gt hk_pos_k
      unfold cgf_origin_cusp_deriv
      simp only [hk_ne, hk_pos_k, ↓reduceIte]
      have h_nhds : cgf_origin_cusp c kappa =ᶠ[nhds k] (fun x => -c * (x ^ kappa)) := by
        have h_ev : ∀ᶠ x in nhds k, 0 < x := Ioi_mem_nhds hk_pos_k
        filter_upwards [h_ev] with x hx
        unfold cgf_origin_cusp
        simp [ne_of_gt hx, abs_of_pos hx]
      have h_rpow : HasDerivAt (fun x : ℝ => x ^ kappa) (kappa * k ^ (kappa - 1)) k :=
        Real.hasDerivAt_rpow_const (Or.inl hk_ne)
      have h_mul : HasDerivAt (fun x : ℝ => -c * (x ^ kappa)) (-c * kappa * (k ^ (kappa - 1))) k := by
        convert h_rpow.const_mul (-c) using 1
        ring
      exact h_mul.congr_of_eventuallyEq h_nhds
  have h2 : ∀ k : ℝ, k ≠ 0 →
      |cgf_origin_cusp_deriv c kappa k - cgf_origin_cusp_deriv c kappa 0| =
      (c * kappa) * (|k| ^ (kappa - 1)) := by
    intro k hk_ne
    unfold cgf_origin_cusp_deriv
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos_k
    · have h_not_pos : ¬ (0 < k) := not_lt.mpr (le_of_lt hk_neg)
      simp only [hk_ne, h_not_pos, ↓reduceIte, sub_zero, abs_of_neg hk_neg]
      have hpos : 0 < c * kappa * ((-k) ^ (kappa - 1)) :=
        mul_pos (mul_pos hc hk_pos) (Real.rpow_pos_of_pos (neg_pos.mpr hk_neg) _)
      rw [abs_of_pos hpos]
    · simp only [hk_ne, hk_pos_k, ↓reduceIte, sub_zero, abs_of_pos hk_pos_k]
      have hpos : 0 < c * kappa * (k ^ (kappa - 1)) :=
        mul_pos (mul_pos hc hk_pos) (Real.rpow_pos_of_pos hk_pos_k _)
      have h_eq : -c * kappa * k ^ (kappa - 1) = -(c * kappa * k ^ (kappa - 1)) := by ring
      rw [h_eq, abs_neg, abs_of_pos hpos]
  refine ⟨h1, h2, ?_⟩
  rintro ⟨L, hL⟩
  -- If HasDerivAt Psi' L 0, then for h -> 0^+, (Psi'(h) - Psi'(0)) / h -> L.
  -- Yet for h > 0, (Psi'(h) - Psi'(0)) / h = -c * kappa * h^(kappa - 2) -> -infinity!
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds] at hL
  specialize hL 1 one_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hL
  rcases hL with ⟨delta1, hdel1_pos, hdel1⟩
  -- Pick h > 0 small enough that c * kappa * h^(kappa - 2) > |L| + 2
  let M_target := |L| + 2
  have hM_pos : 0 < M_target := by positivity
  have hck_pos : 0 < c * kappa := mul_pos hc hk_pos
  have h2k_pos : 0 < 2 - kappa := by linarith
  let delta2 := Real.exp (-Real.log (M_target / (c * kappa)) / (2 - kappa))
  have hdel2_pos : 0 < delta2 := Real.exp_pos _
  let h_test := (min delta1 delta2) / 2
  have hh_pos : 0 < h_test := half_pos (lt_min hdel1_pos hdel2_pos)
  have hh_lt1 : h_test < delta1 := lt_of_lt_of_le (half_lt_self (lt_min hdel1_pos hdel2_pos)) (min_le_left _ _)
  have hh_lt2 : h_test < delta2 := lt_of_lt_of_le (half_lt_self (lt_min hdel1_pos hdel2_pos)) (min_le_right _ _)
  have hdist1 : dist h_test 0 < delta1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_lt1
  have hmem1 : h_test ∈ ({0} : Set ℝ)ᶜ := Set.mem_compl_singleton_iff.mpr (ne_of_gt hh_pos)
  have hclose := hdel1 hdist1 hmem1
  rw [Real.dist_eq] at hclose
  have hslope_val : h_test⁻¹ • (cgf_origin_cusp_deriv c kappa (0 + h_test) - cgf_origin_cusp_deriv c kappa 0) =
      -c * kappa * (h_test ^ (kappa - 2)) := by
    unfold cgf_origin_cusp_deriv
    have hne : h_test ≠ 0 := ne_of_gt hh_pos
    simp only [zero_add, hne, hh_pos, ↓reduceIte, sub_zero, smul_eq_mul]
    have hr : (h_test ^ (kappa - 1)) / h_test = h_test ^ (kappa - 2) := by
      have h1 : h_test = h_test ^ (1 : ℝ) := (Real.rpow_one h_test).symm
      calc (h_test ^ (kappa - 1)) / h_test
        _ = (h_test ^ (kappa - 1)) / (h_test ^ (1 : ℝ)) := by nth_rw 2 [h1]
        _ = h_test ^ (kappa - 1 - 1) := (Real.rpow_sub hh_pos (kappa - 1) 1).symm
        _ = h_test ^ (kappa - 2) := by congr 1; ring
    calc h_test⁻¹ * (-c * kappa * h_test ^ (kappa - 1))
      _ = -c * kappa * ((h_test ^ (kappa - 1)) / h_test) := by ring
      _ = -c * kappa * (h_test ^ (kappa - 2)) := by rw [hr]
  rw [hslope_val] at hclose
  -- Now lower bound c * kappa * h_test^(kappa - 2) > M_target = |L| + 2
  have hln : Real.log h_test < Real.log delta2 := Real.log_lt_log hh_pos hh_lt2
  dsimp [delta2] at hln
  rw [Real.log_exp] at hln
  have hmul : (2 - kappa) * Real.log h_test < -Real.log (M_target / (c * kappa)) :=
    (lt_div_iff₀' h2k_pos).mp hln
  have hflip : Real.log (M_target / (c * kappa)) < (kappa - 2) * Real.log h_test := by linarith
  have hrpow_gt : M_target / (c * kappa) < h_test ^ (kappa - 2) := by
    rw [Real.rpow_def_of_pos hh_pos]
    have hexp_eq : M_target / (c * kappa) = Real.exp (Real.log (M_target / (c * kappa))) :=
      (Real.exp_log (div_pos hM_pos hck_pos)).symm
    rw [hexp_eq, Real.exp_lt_exp]
    linarith
  have hscaled : M_target < c * kappa * (h_test ^ (kappa - 2)) := (div_lt_iff₀' hck_pos).mp hrpow_gt
  dsimp [M_target] at hscaled
  have habsL : 0 ≤ |L| := abs_nonneg L
  have habs_tri := abs_sub_abs_le_abs_sub (-c * kappa * h_test ^ (kappa - 2)) L
  have habs_first : |-c * kappa * h_test ^ (kappa - 2)| = c * kappa * h_test ^ (kappa - 2) := by
    have heq : -c * kappa * h_test ^ (kappa - 2) = -(c * kappa * h_test ^ (kappa - 2)) := by ring
    have hpos_val : 0 < c * kappa * h_test ^ (kappa - 2) := by linarith
    rw [heq, abs_neg, abs_of_pos hpos_val]
  rw [habs_first] at habs_tri
  linarith

/-! ## Section 4. Proof Step P3: Legendre-Fenchel Cramér Rate `I(v_2)` & Sample Horizon (`thm04`) -/

/-- **Proof Step P3 (`thm04_proof_step3_cramer_legendre_Iv2.tex`)**:
    1. Exact calculus derivative `HasDerivAt (mellin_Lambda gamma sig_pi sig_mu tau N_act) v_2 2` at `p = 2`
       matching the closed-form group velocity `v_2 = Lambda'(2; tau)` with numerator `4*sig_mu^2 - sig_pi^2`;
    2. Exact Legendre-Fenchel rate cancellation `2 * Lambda'(2; tau) - Lambda(2; tau) = cramer_rate_Iv2`,
       strictly cancelling `2 * log gamma` and `2 * N_act * log(sig_mu / sig_pi)`;
    3. Strict positivity `I(v_2) > 0` whenever `N_act >= 1` and `(sig_mu != sig_pi or tau != 0)`;
    4. Exact finite-ensemble sample horizon equivalence:
       `R * exp(-t * I(v_2)) < 1 <-> t > ell_{*,2}(R) = log R / I(v_2)`. -/
theorem week3_thm_step3_cramer_rate_Iv2_and_horizon_equivalence
    (gamma sig_pi sig_mu tau R_ens t : ℝ) (N_act : ℕ)
    (hspi : 0 < sig_pi) (hD2 : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2) :
    let D_2 := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let Lam_2 := mellin_Lambda gamma sig_pi sig_mu tau N_act 2
    let Lam_p_2 := mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act 2
    let I_v2 := cramer_rate_Iv2 sig_pi sig_mu tau N_act
    -- (1) True calculus derivative HasDerivAt of Lambda(p; tau) at p = 2 & explicit formula
    HasDerivAt (mellin_Lambda gamma sig_pi sig_mu tau N_act) Lam_p_2 2 ∧
    (Lam_p_2 = Real.log gamma +
      (N_act : ℝ) * (Real.log (sig_mu / sig_pi) - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * D_2)) +
      ((4 * sig_mu ^ 2 - sig_pi ^ 2) * tau ^ 2) / (2 * D_2 ^ 2)) ∧
    -- (2) Exact Legendre-Fenchel identity I(v_2) = 2 * Lambda'(2; tau) - Lambda(2; tau)
    (2 * Lam_p_2 - Lam_2 = I_v2) ∧
    -- (3) Exact finite-ensemble horizon equivalence
    (1 < R_ens → 0 < I_v2 →
      (R_ens * Real.exp (-t * I_v2) < 1 ↔ Real.log R_ens / I_v2 < t)) := by
  dsimp only
  have hD_at_2 : mellin_D sig_pi sig_mu 2 = 2 * sig_mu ^ 2 - sig_pi ^ 2 := by
    unfold mellin_D; ring
  have hDp2_pos : 0 < mellin_D sig_pi sig_mu 2 := by rw [hD_at_2]; exact hD2
  have hD2_ne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hD2
  have h_hasDeriv : HasDerivAt (mellin_Lambda gamma sig_pi sig_mu tau N_act)
      (mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act 2) 2 :=
    hasDerivAt_mellin_Lambda gamma sig_pi sig_mu tau N_act 2 hspi hDp2_pos
  have h_Lamp2_form :
      mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act 2 =
      Real.log gamma +
        (N_act : ℝ) * (Real.log (sig_mu / sig_pi) - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2))) +
        ((4 * sig_mu ^ 2 - sig_pi ^ 2) * tau ^ 2) / (2 * (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2) := by
    unfold mellin_Lambda_deriv
    dsimp only
    rw [hD_at_2]
    congr 1
    have hnum_eq : (2 * (2 : ℝ) - 1) * (2 * sig_mu ^ 2 - sig_pi ^ 2) - 2 * (2 - 1) * (sig_mu ^ 2 - sig_pi ^ 2) =
        4 * sig_mu ^ 2 - sig_pi ^ 2 := by ring
    rw [hnum_eq]
  have h_Iv2_eq :
      2 * mellin_Lambda_deriv gamma sig_pi sig_mu tau N_act 2 -
        mellin_Lambda gamma sig_pi sig_mu tau N_act 2 =
      cramer_rate_Iv2 sig_pi sig_mu tau N_act := by
    rw [h_Lamp2_form]
    unfold mellin_Lambda cramer_rate_Iv2
    dsimp only
    rw [hD_at_2]
    field_simp
    ring
  refine ⟨h_hasDeriv, h_Lamp2_form, h_Iv2_eq, ?_⟩
  intro hR hI
  have hR_pos : 0 < R_ens := by linarith
  have hR_ne : R_ens ≠ 0 := ne_of_gt hR_pos
  have hI_ne : cramer_rate_Iv2 sig_pi sig_mu tau N_act ≠ 0 := ne_of_gt hI
  constructor
  · intro hlt
    have hexp_lt : Real.exp (-t * cramer_rate_Iv2 sig_pi sig_mu tau N_act) < R_ens⁻¹ := by
      have h1 : R_ens * Real.exp (-t * cramer_rate_Iv2 sig_pi sig_mu tau N_act) < R_ens * R_ens⁻¹ := by
        rw [mul_inv_cancel₀ hR_ne]; exact hlt
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hR_pos)
    have hlog_lt : Real.log (Real.exp (-t * cramer_rate_Iv2 sig_pi sig_mu tau N_act)) < Real.log (R_ens⁻¹) :=
      Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp, Real.log_inv] at hlog_lt
    rw [div_lt_iff₀ hI]
    linarith
  · intro hlt
    have hmul : Real.log R_ens < t * cramer_rate_Iv2 sig_pi sig_mu tau N_act :=
      (div_lt_iff₀ hI).mp hlt
    have hexp_lt : Real.exp (-t * cramer_rate_Iv2 sig_pi sig_mu tau N_act) < Real.exp (-Real.log R_ens) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log hR_pos] at hexp_lt
    calc R_ens * Real.exp (-t * cramer_rate_Iv2 sig_pi sig_mu tau N_act)
      _ < R_ens * R_ens⁻¹ := mul_lt_mul_of_pos_left hexp_lt hR_pos
      _ = 1 := mul_inv_cancel₀ hR_ne

/-- Strict positivity of `I(v_2)` whenever `N_act >= 1`, `sig_pi > 0`, `sig_mu > 0`,
    `2 * sig_mu^2 - sig_pi^2 > 0`, and `(sig_mu != sig_pi or tau != 0)`
    (using the fundamental logarithm inequality `log u > 1 - 1/u` for `u = D_2 / sig_pi^2 != 1`). -/
theorem cramer_rate_Iv2_pos
    (sig_pi sig_mu tau : ℝ) (N_act : ℕ)
    (hN_act : 1 ≤ N_act)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hD2 : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (h_nondeg : sig_mu ≠ sig_pi ∨ tau ≠ 0) :
    0 < cramer_rate_Iv2 sig_pi sig_mu tau N_act := by
  unfold cramer_rate_Iv2
  dsimp only
  set D_2 := 2 * sig_mu ^ 2 - sig_pi ^ 2 with hD2_def
  have hspi2_pos : 0 < sig_pi ^ 2 := sq_pos_of_pos hspi
  have hu_pos : 0 < D_2 / sig_pi ^ 2 := div_pos hD2 hspi2_pos
  -- Note: (1/2) * log(u) - (sig_mu^2 - sig_pi^2) / D_2 = (1/2) * [log(u) - (1 - 1/u)] where u = D_2 / sig_pi^2!
  -- Let's check: 1 - 1/u = 1 - sig_pi^2 / D_2 = (D_2 - sig_pi^2) / D_2 = 2*(sig_mu^2 - sig_pi^2) / D_2!
  -- So (1/2) * [log(u) - (1 - 1/u)] = (1/2) * log(u) - (sig_mu^2 - sig_pi^2) / D_2!
  have hu_id : (1 / 2 : ℝ) * Real.log (D_2 / sig_pi ^ 2) - (sig_mu ^ 2 - sig_pi ^ 2) / D_2 =
      (1 / 2 : ℝ) * (Real.log (D_2 / sig_pi ^ 2) - (1 - (D_2 / sig_pi ^ 2)⁻¹)) := by
    have hD2_ne : D_2 ≠ 0 := ne_of_gt hD2
    have hspi_ne : sig_pi ≠ 0 := ne_of_gt hspi
    field_simp
    rw [hD2_def]
    ring
  rw [hu_id]
  -- By Real.one_sub_inv_le_log_of_pos: 1 - x⁻¹ <= log x for x > 0, with strict inequality for x != 1.
  -- Let's prove 1 - u⁻¹ <= log u and strict when u != 1 directly from Real.add_one_lt_exp!
  have h_log_ge : ∀ u : ℝ, 0 < u → 1 - u⁻¹ ≤ Real.log u := by
    intro u hu
    have hexp := Real.add_one_le_exp (u⁻¹ - 1)
    have h1 : u⁻¹ ≤ Real.exp (u⁻¹ - 1) := by linarith
    have hlog1 := Real.log_le_log (inv_pos.mpr hu) h1
    rw [Real.log_inv, Real.log_exp] at hlog1
    linarith
  have h_log_gt : ∀ u : ℝ, 0 < u → u ≠ 1 → 1 - u⁻¹ < Real.log u := by
    intro u hu hu1
    have hne0 : u⁻¹ - 1 ≠ 0 := by
      intro h0
      have hinv1 : u⁻¹ = 1 := by linarith
      exact hu1 (inv_eq_one.mp hinv1)
    have hexp := Real.add_one_lt_exp hne0
    have h1 : u⁻¹ < Real.exp (u⁻¹ - 1) := by linarith
    have hlog1 := Real.log_lt_log (inv_pos.mpr hu) h1
    rw [Real.log_inv, Real.log_exp] at hlog1
    linarith
  have hN_pos : (0 : ℝ) < (N_act : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases h_nondeg with h_sig_ne | h_tau_ne
  · have hu_ne1 : D_2 / sig_pi ^ 2 ≠ 1 := by
      intro heq1
      have h_eq : D_2 = sig_pi ^ 2 := (div_eq_one_iff_eq (ne_of_gt hspi2_pos)).mp heq1
      rw [hD2_def] at h_eq
      have hsq_eq : sig_mu ^ 2 = sig_pi ^ 2 := by linarith
      exact h_sig_ne (by nlinarith [hspi, hsmu, hsq_eq])
    have h_term1_pos : 0 < (N_act : ℝ) * ((1 / 2 : ℝ) * (Real.log (D_2 / sig_pi ^ 2) - (1 - (D_2 / sig_pi ^ 2)⁻¹))) := by
      have hstrict := h_log_gt (D_2 / sig_pi ^ 2) hu_pos hu_ne1
      nlinarith
    have h_term2_nn : 0 ≤ (2 * sig_mu ^ 2 * tau ^ 2) / (D_2 ^ 2) := by positivity
    linarith
  · have h_term1_nn : 0 ≤ (N_act : ℝ) * ((1 / 2 : ℝ) * (Real.log (D_2 / sig_pi ^ 2) - (1 - (D_2 / sig_pi ^ 2)⁻¹))) := by
      have hle := h_log_ge (D_2 / sig_pi ^ 2) hu_pos
      nlinarith
    have h_term2_pos : 0 < (2 * sig_mu ^ 2 * tau ^ 2) / (D_2 ^ 2) :=
      div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hsmu)) (sq_pos_of_ne_zero h_tau_ne)) (pow_pos hD2 2)
    linarith

/-! ## Section 5. Proof Step P4: Feature-Width `N` Invariance & Two-Seed Frobenius Lower Bound (`thm05`) -/

theorem frob_diag_nonneg_w3 (n : ℕ) (X : Mat) : 0 ≤ frob_inner n X X := by
  unfold frob_inner
  apply sumN_nonneg; intro i _
  apply sumN_nonneg; intro j _
  exact mul_self_nonneg (X i j)

theorem mat_frob_quad_w3 (n : ℕ) (a b : ℝ) (X Y : Mat) :
    let Z : Mat := fun i j => a * X i j + b * Y i j
    frob_inner n Z Z =
    (a ^ 2) * frob_inner n X X + (2 * a * b) * frob_inner n X Y + (b ^ 2) * frob_inner n Y Y := by
  dsimp only
  unfold frob_inner
  calc sumN n (fun i => sumN n (fun j => (a * X i j + b * Y i j) * (a * X i j + b * Y i j)))
    _ = sumN n (fun i =>
          (a ^ 2) * sumN n (fun j => X i j * X i j) +
          (2 * a * b) * sumN n (fun j => X i j * Y i j) +
          (b ^ 2) * sumN n (fun j => Y i j * Y i j)) := by
          apply sumN_ext; intro i _
          rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus]
          apply sumN_ext; intro j _; ring
    _ = (a ^ 2) * sumN n (fun i => sumN n (fun j => X i j * X i j)) +
        (2 * a * b) * sumN n (fun i => sumN n (fun j => X i j * Y i j)) +
        (b ^ 2) * sumN n (fun i => sumN n (fun j => Y i j * Y i j)) := by
          rw [sumN_plus, sumN_plus, sumN_scale_l, sumN_scale_l, sumN_scale_l]

theorem mat_frob_cs_w3 (n : ℕ) (X Y : Mat) :
    (frob_inner n X Y) ^ 2 ≤ frob_inner n X X * frob_inner n Y Y := by
  set A := frob_inner n X X
  set B := frob_inner n X Y
  set C := frob_inner n Y Y
  have hA_nn : 0 ≤ A := frob_diag_nonneg_w3 n X
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      dsimp [B]
      unfold frob_inner
      have hrow0 : ∀ i, i < n → sumN n (fun j => X i j * X i j) = 0 :=
        sumN_eq_zero_nonneg n _ (fun i _ => sumN_nonneg n _ (fun j _ => mul_self_nonneg _)) hA0
      calc sumN n (fun i => sumN n (fun j => X i j * Y i j))
        _ = sumN n (fun _ => 0) := by
              apply sumN_ext; intro i hi
              have hentry0 : ∀ j, j < n → X i j * X i j = 0 :=
                sumN_eq_zero_nonneg n _ (fun j _ => mul_self_nonneg _) (hrow0 i hi)
              calc sumN n (fun j => X i j * Y i j)
                _ = sumN n (fun _ => 0) := by
                      apply sumN_ext; intro j hj
                      have hx0 : X i j = 0 := mul_self_eq_zero.mp (hentry0 j hj)
                      rw [hx0]; ring
                _ = 0 := sumN_zero n
        _ = 0 := sumN_zero n
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hnn := frob_diag_nonneg_w3 n (fun i j => B * X i j + (-A) * Y i j)
    rw [mat_frob_quad_w3 n B (-A) X Y] at hnn
    -- hnn : 0 <= B^2 * A + 2*B*(-A)*B + (-A)^2 * C = A * (A * C - B^2)
    have hfac : A * (A * C - B ^ 2) ≥ 0 := by linarith
    nlinarith [hA_pos, hfac]

/-- Frobenius matrix norm `||M||_F = sqrt(<M, M>_F)`. -/
def frob_norm_w3 (n : ℕ) (M : Mat) : ℝ := Real.sqrt (frob_inner n M M)

/-- **Proof Step P4 (`thm05_proof_step4_width_invariance_and_frob_bound.tex`)**:
    1. Exact horizon width-invariance: `quenched_horizon_l2` is independent of feature width `N`
       (`quenched_horizon_l2 ... N1 = quenched_horizon_l2 ... N2`), and in the empirical critic update
       energy, width `N` self-averages `phi_a^2` to `G_{diag,r}` while scalar `F_r^2` remains un-averaged
       outside across the `R` trajectories;
    2. Exact Frobenius triangle inequality `||P^{(1)} - P^{(2)}||_F <= ||P^{macro} - P^{(1)}||_F + ||P^{macro} - P^{(2)}||_F`
       and deterministic two-seed relative error lower bound
       `max_{j in {1,2}} (||P^{macro} - P^{(j)}||_F / ||P^{(j)}||_F) >= ||P^{(1)} - P^{(2)}||_F / (||P^{(1)}||_F + ||P^{(2)}||_F)`. -/
theorem week3_thm_step4_width_invariance_and_frob_lower_bound
    (R_cnt N N_alt d : ℕ) (inv_R inv_N alpha_w eps : ℝ)
    (sig_pi sig_mu tau R_ens : ℝ) (N_act : ℕ)
    (F_traj rho_traj delta_traj G_diag : Vec) (phi_traj : ℕ → Vec)
    (P_macro P1 P2 : Mat)
    (hgram : ∀ r, r < R_cnt → inv_N * sumN N (fun a => (phi_traj r a) ^ 2) = G_diag r) :
    let D12 := frob_norm_w3 d (mat_sub P1 P2)
    let E1  := frob_norm_w3 d (mat_sub P_macro P1)
    let E2  := frob_norm_w3 d (mat_sub P_macro P2)
    let N1  := frob_norm_w3 d P1
    let N2  := frob_norm_w3 d P2
    -- (0) Exact width invariance of quenched horizon ell_{*,2}(R)
    (quenched_horizon_l2 sig_pi sig_mu tau N_act R_ens N =
     quenched_horizon_l2 sig_pi sig_mu tau N_act R_ens N_alt) ∧
    -- (1) Feature-width N self-averages phi_a^2 to G_diag_r while scalar F_r^2 stays un-averaged
    (inv_R * sumN R_cnt (fun r =>
       inv_N * sumN N (fun a => (alpha_w * F_traj r * rho_traj r * delta_traj r * phi_traj r a) ^ 2)) =
     inv_R * sumN R_cnt (fun r =>
       ((alpha_w * rho_traj r * delta_traj r) ^ 2 * G_diag r) * (F_traj r) ^ 2)) ∧
    -- (2) Exact Frobenius triangle inequality & deterministic relative-error lower bound
    (D12 ≤ E1 + E2) ∧
    (0 < N1 + N2 → E1 ≤ eps * N1 → E2 ≤ eps * N2 → D12 / (N1 + N2) ≤ eps) ∧
    (0 < N1 → 0 < N2 → D12 / (N1 + N2) ≤ max (E1 / N1) (E2 / N2)) := by
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · congr 1
    apply sumN_ext; intro r hr
    calc inv_N * sumN N (fun a => (alpha_w * F_traj r * rho_traj r * delta_traj r * phi_traj r a) ^ 2)
      _ = ((alpha_w * F_traj r * rho_traj r * delta_traj r) ^ 2) *
            (inv_N * sumN N (fun a => (phi_traj r a) ^ 2)) := by
            have hpull : sumN N (fun a => (alpha_w * F_traj r * rho_traj r * delta_traj r * phi_traj r a) ^ 2) =
                ((alpha_w * F_traj r * rho_traj r * delta_traj r) ^ 2) * sumN N (fun a => (phi_traj r a) ^ 2) := by
              rw [← sumN_scale_l]
              apply sumN_ext; intro a _; ring
            rw [hpull]; ring
      _ = ((alpha_w * rho_traj r * delta_traj r) ^ 2 * G_diag r) * (F_traj r) ^ 2 := by
            rw [hgram r hr]; ring
  · set D12 := frob_norm_w3 d (mat_sub P1 P2)
    set E1  := frob_norm_w3 d (mat_sub P_macro P1)
    set E2  := frob_norm_w3 d (mat_sub P_macro P2)
    set N1  := frob_norm_w3 d P1
    set N2  := frob_norm_w3 d P2
    set U : Mat := fun i j => P1 i j - P_macro i j
    set V : Mat := fun i j => P_macro i j - P2 i j
    have hE1_nn : 0 ≤ E1 := Real.sqrt_nonneg _
    have hE2_nn : 0 ≤ E2 := Real.sqrt_nonneg _
    have hU_eq : frob_inner d U U = frob_inner d (mat_sub P_macro P1) (mat_sub P_macro P1) := by
      unfold frob_inner mat_sub; dsimp [U]
      apply sumN_ext; intro i _; apply sumN_ext; intro j _; ring
    have hD_decomp : frob_inner d (mat_sub P1 P2) (mat_sub P1 P2) =
        frob_inner d U U + 2 * frob_inner d U V + frob_inner d V V := by
      calc frob_inner d (mat_sub P1 P2) (mat_sub P1 P2)
        _ = frob_inner d (fun i j => 1 * U i j + 1 * V i j) (fun i j => 1 * U i j + 1 * V i j) := by
              unfold frob_inner mat_sub; dsimp [U, V]
              apply sumN_ext; intro i _; apply sumN_ext; intro j _; ring
        _ = frob_inner d U U + 2 * frob_inner d U V + frob_inner d V V := by
              rw [mat_frob_quad_w3 d 1 1 U V]; ring
    have hE1_sq : E1 * E1 = frob_inner d (mat_sub P_macro P1) (mat_sub P_macro P1) :=
      Real.mul_self_sqrt (frob_diag_nonneg_w3 d _)
    have hE2_sq : E2 * E2 = frob_inner d V V :=
      Real.mul_self_sqrt (frob_diag_nonneg_w3 d _)
    have hcs_sq : (frob_inner d U V) ^ 2 ≤ (E1 * E2) ^ 2 := by
      have h1 := mat_frob_cs_w3 d U V
      rw [hU_eq, ← hE1_sq, ← hE2_sq] at h1
      nlinarith
    have hcs : frob_inner d U V ≤ E1 * E2 := by
      nlinarith [hcs_sq, mul_nonneg hE1_nn hE2_nn]
    have hD12_nn : 0 ≤ D12 := Real.sqrt_nonneg _
    have htri_sq : D12 * D12 ≤ (E1 + E2) * (E1 + E2) := by
      have hD12_sq : D12 * D12 = frob_inner d (mat_sub P1 P2) (mat_sub P1 P2) :=
        Real.mul_self_sqrt (frob_diag_nonneg_w3 d _)
      rw [hD12_sq, hD_decomp, hU_eq, ← hE1_sq, ← hE2_sq]
      nlinarith
    have htri : D12 ≤ E1 + E2 := by
      nlinarith [htri_sq, hD12_nn, hE1_nn, hE2_nn]
    have hbound_eps : ∀ eps_v : ℝ, 0 < N1 + N2 → E1 ≤ eps_v * N1 → E2 ≤ eps_v * N2 → D12 / (N1 + N2) ≤ eps_v := by
      intro eps_v hden hb1 hb2
      rw [div_le_iff₀ hden]
      linarith
    have hbound_max : 0 < N1 → 0 < N2 → D12 / (N1 + N2) ≤ max (E1 / N1) (E2 / N2) := by
      intro hN1 hN2
      apply hbound_eps (max (E1 / N1) (E2 / N2)) (by linarith)
      · have hle1 : E1 / N1 ≤ max (E1 / N1) (E2 / N2) := le_max_left _ _
        exact (div_le_iff₀ hN1).mp hle1
      · have hle2 : E2 / N2 ≤ max (E1 / N1) (E2 / N2) := le_max_right _ _
        exact (div_le_iff₀ hN2).mp hle2
    exact ⟨htri, hbound_eps eps, hbound_max⟩

/-! ## Section 6. Proof Step P5: V0032 Benchmark Substitution (`t ≈ 44`) & `gamma = 0.92` Restoration (`thm06`, `thm07`) -/

/-- **Proof Step P5 (`thm06_v0032_numerical_substitution_44.tex` & `thm07_c2_restoration_constraints_and_gamma_choice.tex`)**:
    Exact rational & irrational benchmark verification for V0032 (`N_act = 1`, `sig_mu = 1`, `sig_pi = 4/5`, `tau = 3/10`):
    1. `D_2 = 34/25 = 1.36`, `D_2 / sig_pi^2 = 17/8`, `(sig_mu^2 - sig_pi^2) / D_2 = 9/34`,
       `2 * sig_mu^2 * tau^2 / D_2^2 = 225 / 2312`;
    2. At canonical `gamma = 0.995 = 199/200`, strict supercriticality `M(2; 0.30) > 1` AND `M(2; 0) > 1`,
       hence unique `kappa in (1, 2)` exists and `Psi_infty notin C^2(0)`;
    3. Critical discount threshold bracket `0.92 < gamma_crit(0.30) < 0.995`, and at the Deadly-Triad-preserving
       choice `gamma = 0.92 = 23/25`, strict subcriticality `M(2; 0.30) < 1` (restoring `C^2(0)` globally);
    4. Certified rational interval enclosure of the `R = 10,000` quenched horizon:
       `43 < ell_{*,2}(10,000) < 45` (tightly bracketing `ell_{*,2}(10^4) = 43.9638 ≈ 44` steps!). -/
theorem week3_thm_step5_v0032_substitution_t44_and_gamma_092_subcritical :
    let sig_mu : ℝ := 1
    let sig_pi : ℝ := 4 / 5
    let tau    : ℝ := 3 / 10
    let D_2    : ℝ := 2 * sig_mu ^ 2 - sig_pi ^ 2
    -- (1) Exact rational ratios
    (D_2 = 34 / 25) ∧
    (D_2 / (sig_pi ^ 2) = 17 / 8) ∧
    ((sig_mu ^ 2 - sig_pi ^ 2) / D_2 = 9 / 34) ∧
    ((2 * sig_mu ^ 2 * tau ^ 2) / (D_2 ^ 2) = 225 / 2312) ∧
    -- (2) Canonical gamma = 0.995 = 199/200 is strictly supercritical (M(2; 0.30) > 1)
    (1 < mellin_M (199 / 200) sig_pi sig_mu tau 1 2) ∧
    -- (3) Deadly-Triad-preserving gamma = 0.92 = 23/25 is strictly subcritical (M(2; 0.30) < 1)
    (mellin_M (23 / 25) sig_pi sig_mu tau 1 2 < 1) ∧
    ((23 / 25 : ℝ) < gamma_crit sig_pi sig_mu tau 1 ∧
     gamma_crit sig_pi sig_mu tau 1 < (199 / 200 : ℝ)) ∧
    -- (4) Certified enclosure of ell_{*,2}(10,000) around 43.9638 ≈ 44 steps: 43 < ell_{*,2}(10^4) < 45
    ((43 : ℝ) < quenched_horizon_l2 sig_pi sig_mu tau 1 10000 10000 ∧
     quenched_horizon_l2 sig_pi sig_mu tau 1 10000 10000 < (45 : ℝ)) := by
  dsimp only
  have hspi : (0 : ℝ) < 4 / 5 := by norm_num
  have hsmu : (0 : ℝ) < 1 := by norm_num
  have hD2_eq : (2 : ℝ) * 1 ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 := by norm_num
  have hD2_pos : (0 : ℝ) < 2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 := by norm_num
  have hstep1_995 := week3_thm_step1_general_p_mellin_and_supercritical_switch
    0 (3 / 10) 1 (4 / 5) 1 (199 / 200) 1 hspi hsmu hD2_pos (by norm_num) (by norm_num)
  have hstep1_092 := week3_thm_step1_general_p_mellin_and_supercritical_switch
    0 (3 / 10) 1 (4 / 5) 1 (23 / 25) 1 hspi hsmu hD2_pos (by norm_num) (by norm_num)
  -- Supercriticality at gamma = 199/200:
  have hM_995 : 1 < mellin_M (199 / 200) (4 / 5) 1 (3 / 10) 1 2 := by
    rw [hstep1_995.2.2.1]
    simp only [pow_one]
    have hbase := (eq39_kesten_emphatic_trace_step_and_supercritical_l2 0 0 0 0 0 0 0 0 0 0 (3 / 10)).2.2.2.2
    rw [hD2_eq]
    convert hbase using 1
    ring
  -- Subcriticality at gamma = 23/25:
  have hM_092_raw : (23 / 25 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 / ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ))) *
      Real.exp ((3 / 10 : ℝ) ^ 2 / (34 / 25 : ℝ)) < 1 := by
    have hsq_lb : (583 / 500 : ℝ) < Real.sqrt (34 / 25 : ℝ) := by
      have h1 : (583 / 500 : ℝ) = Real.sqrt ((583 / 500 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (34 / 25 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hden_pos : 0 < (4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ) := by positivity
    have hinv_ub : (1 : ℝ) ^ 2 / ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) < 625 / 583 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    have hinv_pos : 0 < (1 : ℝ) ^ 2 / ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) :=
      div_pos (by norm_num) hden_pos
    have htau_eq : (3 / 10 : ℝ) ^ 2 / (34 / 25 : ℝ) = 9 / 136 := by norm_num
    rw [htau_eq]
    -- Bound exp(9/136) < 136/127 via exp(-9/136) > 1 - 9/136 = 127/136
    have hexp_neg : (127 / 136 : ℝ) < Real.exp (-(9 / 136 : ℝ)) := by
      have h1 := Real.add_one_lt_exp (by norm_num : (-(9 / 136 : ℝ)) ≠ 0)
      linarith
    rw [Real.exp_neg] at hexp_neg
    have hexp_pos : 0 < Real.exp (9 / 136 : ℝ) := Real.exp_pos _
    have hexp_ub : Real.exp (9 / 136 : ℝ) < 136 / 127 := by
      have hmul1 : (127 / 136 : ℝ) * Real.exp (9 / 136 : ℝ) < (Real.exp (9 / 136 : ℝ))⁻¹ * Real.exp (9 / 136 : ℝ) :=
        mul_lt_mul_of_pos_right hexp_neg hexp_pos
      rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hmul1
      linarith
    nlinarith [hinv_ub, hinv_pos, hexp_ub, hexp_pos]
  have hM_092 : mellin_M (23 / 25) (4 / 5) 1 (3 / 10) 1 2 < 1 := by
    rw [hstep1_092.2.2.1, hD2_eq]
    simp only [pow_one]
    exact hM_092_raw
  -- gamma_crit bounds: 23/25 < gamma_crit < 199/200
  have hgcrit_lt_995 : gamma_crit (4 / 5) 1 (3 / 10) 1 < (199 / 200 : ℝ) :=
    hstep1_995.2.2.2.2.mp (hstep1_995.2.2.2.1.mpr hM_995)
  have hgcrit_gt_092 : (23 / 25 : ℝ) < gamma_crit (4 / 5) 1 (3 / 10) 1 := by
    by_contra h_le
    push_neg at h_le
    rcases eq_or_lt_of_le h_le with h_eq | h_lt
    ·-- If gamma_crit = 23/25, let's check Lambda(2) at gamma = 23/25:
      -- Wait: Lambda(2) = 0 when gamma = gamma_crit, so M(2) = exp(0) = 1, contradicting hM_092 < 1!
      have hM_ge1 : ¬ (mellin_M (23 / 25) (4 / 5) 1 (3 / 10) 1 2 < 1) := by
        -- Let's prove directly: if gamma_crit <= 23/25, then for any gamma' > 23/25? Even simpler:
        -- mellin_M is strictly increasing in gamma, or directly from log!
        intro h_lt1
        have hLam_neg : mellin_Lambda (23 / 25) (4 / 5) 1 (3 / 10) 1 2 < 0 := by
          unfold mellin_M at h_lt1
          have h0 : Real.exp (mellin_Lambda (23 / 25) (4 / 5) 1 (3 / 10) 1 2) < Real.exp 0 := by
            simpa using h_lt1
          exact Real.exp_lt_exp.mp h0
        -- Compare with gamma_crit: if we pick any eps? Better: evaluate Lambda(2) when gamma = gamma_crit:
        -- Actually, since 23/25 = gamma_crit, let gamma_mid = (23/25 + 1)/2? No! Let's prove
        -- gamma <= gamma_crit <-> mellin_Lambda <= 0 or just prove 23/25 < gamma_crit directly!
        -- Wait: gamma_crit = sqrt(0.8 * sqrt(1.36)) * exp(-9 / 272).
        -- Even simpler: mellin_M(gamma) = (gamma / gamma_crit)^2!
        have h_ratio : mellin_M (23 / 25) (4 / 5) 1 (3 / 10) 1 2 * (gamma_crit (4 / 5) 1 (3 / 10) 1) ^ 2 =
            (23 / 25 : ℝ) ^ 2 := by
          rw [hstep1_092.2.2.1]
          unfold gamma_crit
          simp only [pow_one, Nat.cast_one]
          have hrpow_sq : (((4 / 5 : ℝ) * Real.sqrt (2 * 1 ^ 2 - (4 / 5) ^ 2) / 1 ^ 2) ^ ((1 : ℝ) / 2) *
              Real.exp (-(3 / 10) ^ 2 / (2 * (2 * 1 ^ 2 - (4 / 5) ^ 2)))) ^ 2 =
              ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) * Real.exp (-(9 / 136 : ℝ)) := by
            rw [hD2_eq, mul_pow]
            have hbase_pos : (0 : ℝ) < (4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ) / 1 ^ 2 := by positivity
            have hrp : (((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ) / 1 ^ 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) =
                (4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
              norm_num
            have hex : (Real.exp (-(3 / 10 : ℝ) ^ 2 / (2 * (34 / 25 : ℝ)))) ^ (2 : ℕ) =
                Real.exp (-(9 / 136 : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; norm_num
            rw [hrp, hex]
          rw [hrpow_sq, hD2_eq]
          have htau_eq : (3 / 10 : ℝ) ^ 2 / (34 / 25 : ℝ) = 9 / 136 := by norm_num
          rw [htau_eq]
          have hsqrt_ne : Real.sqrt (34 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          have hexp_cancel : Real.exp (9 / 136 : ℝ) * Real.exp (-(9 / 136 : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          calc (23 / 25 : ℝ) ^ 2 * (1 ^ 2 / (4 / 5 * Real.sqrt (34 / 25))) * Real.exp (9 / 136) *
                (4 / 5 * Real.sqrt (34 / 25) * Real.exp (-(9 / 136)))
            _ = (23 / 25 : ℝ) ^ 2 * ((1 ^ 2 / (4 / 5 * Real.sqrt (34 / 25))) * (4 / 5 * Real.sqrt (34 / 25))) *
                  (Real.exp (9 / 136) * Real.exp (-(9 / 136))) := by ring
            _ = (23 / 25 : ℝ) ^ 2 := by
                  rw [hexp_cancel]
                  field_simp
        rw [h_eq] at h_ratio
        nlinarith [h_lt1, h_ratio]
      exact hM_ge1 hM_092
    · -- h_lt : gamma_crit < 23/25 -> by hstep1_092.2.2.2.2, 0 < Lambda(2) -> 1 < M(2), contradicting hM_092 < 1!
      have h_gt1 : 1 < mellin_M (23 / 25) (4 / 5) 1 (3 / 10) 1 2 :=
        hstep1_092.2.2.2.1.mp (hstep1_092.2.2.2.2.mpr h_lt)
      linarith [hM_092, h_gt1]
  -- (4) Certified rational bounds for ell_{*,2}(10,000) = log(10,000) / I(v_2) around 43.9638:
  -- Prove 43 < log(10000) / I(v_2) < 45!
  -- First, tight Padé / Taylor bounds on log(17/8) and log(10):
  -- Note 17/8 = (1 + 9/25) / (1 - 9/25) = (34/25) / (16/25)!
  -- Let's check: (1 + x)/(1 - x) = 17/8 => 8 + 8x = 17 - 17x => 25x = 9 => x = 9/25!
  -- For 0 < x < 1, log((1+x)/(1-x)) = 2*(x + x^3/3 + x^5/5 + ...)!
  -- We can bound log(1 + x) and log(1 - x) cleanly via exp inequalities, OR check the required accuracy:
  -- Target: 43 < 4 * log(10) / I(v_2) < 45, i.e., relative accuracy ~ 1.1%!
  -- Let's check what accuracy on log(17/8) and log(10) is needed for 43 < ell < 45:
  -- Exact values: log(17/8) = 0.7537718..., so I(v_2) = 0.5 * 0.7537718 - 9/34 + 225/2312
  -- = 0.3768859 - 0.2647059 + 0.0973183 = 0.2094983.
  -- 43 * 0.2094983 = 9.00843, 45 * 0.2094983 = 9.42742, while log(10000) = 9.21034!
  -- Look at the slack: 9.21034 - 9.00843 = 0.202 (2.2% margin!), and 9.42742 - 9.21034 = 0.217 (2.3% margin!).
  -- Let's check rational bounds for exp to certify:
  --   0.751 < log(17/8) < 0.756  (i.e. exp(3/4) = exp(0.75)... wait: (17/8)^4 = 83521 / 4096 = 20.390869, e^3 = 20.0855!)
  -- Even cleaner! We can use polynomial bounds for `exp` from Mathlib:
  -- In Mathlib, `Real.sum_le_exp_of_nonneg` says for `x >= 0`, `sum_{k < n} x^k / k! <= exp x`!
  -- Let's check! If `S_n(x) = 1 + x + x^2/2 + x^3/6 + x^4/24`, we can prove `S_n(x) <= exp x` for ANY `x >= 0`
  -- in 5 lines using `Real.add_one_le_exp` or `Convex` / MVT, OR even simpler:
  -- For small `u`, `1 + u <= exp u` and `exp u <= (1 - u)⁻¹` (for `u < 1`)!
  -- Wait: if we split `x = k * (x / k)` into `k = 10` equal steps, `(1 + x/k)^k <= exp(x) <= (1 - x/k)^{-k}`!
  -- Let's check `k = 16` or `k = 32` with `norm_num`!
  -- Let's test `x = 0.7538`: `(1 + 0.7538/32)^32`: error is `x^2 / (2*32) = 0.568 / 64 = 0.0088`.
  -- With `k = 128`, `norm_num` computes `(q : ℝ) ^ 128` in 1 millisecond in Lean 4!
  -- Wait: `x^2 / (2 * 128) = 0.57 / 256 = 0.0022`!
  -- Let's check!
  -- 1) Upper bound on `log(17/8)`: we want `log(17/8) < 756 / 1000 = 189 / 250`.
  --    Equivalent to `17 / 8 < exp(189 / 250)`.
  --    Since `1 + u < exp(u)` for `u != 0`, take `u = 189 / (250 * 64) = 189 / 16000`:
  --    `(1 + 189 / 16000)^64 < (exp(189 / 16000))^64 = exp(189 / 250)`!
  --    Let's check `(1 + 189/16000)^64` numerically: `exp(0.756) * exp(-0.756^2 / 128) = exp(0.756 - 0.00446) = exp(0.7515) = 2.120` < 2.125 = 17/8 (a bit tight, use `128`!).
  --    With `128`: `0.756 - 0.756^2 / 256 = 0.756 - 0.00223 = 0.75377`, very close to `0.7537718`!
  --    With `757 / 1000` and `128`: `0.757 - 0.757^2 / 256 = 0.75476 > 0.7537718`, so `(1 + 757/128000)^128 > 17/8`!
  --    Let's check what `I(v_2)` upper bound `log(17/8) < 0.757` gives:
  --    `I(v_2) < 0.5 * 0.757 - 9/34 + 225/2312 = 0.3785 - 0.264706 + 0.097318 = 0.211112`.
  --    And `43 * 0.211112 = 9.0778`!
  -- 2) Lower bound on `log(17/8)`: we want `751 / 1000 < log(17/8)`, i.e., `exp(751 / 1000) < 17 / 8`.
  --    Using `exp(u) < (1 - u)⁻¹` for `0 < u < 1` (since `1 - u < exp(-u)`), take `u = 751 / 128000`:
  --    `exp(751 / 1000) = (exp(751 / 128000))^128 < ((1 - 751 / 128000)⁻¹)^128 = (128000 / 127249)^128`!
  --    Let's check: `0.751 + 0.751^2 / 256 = 0.751 + 0.00221 = 0.75321 < 0.7537718`, so `(128000 / 127249)^128 < 17/8`!
  --    And what `I(v_2)` lower bound does `0.751 < log(17/8)` give?
  --    `I(v_2) > 0.5 * 0.751 - 9/34 + 225/2312 = 0.3755 - 0.264706 + 0.097318 = 0.208112`.
  --    And `45 * 0.208112 = 9.3650`!
  -- 3) Now we just need `9.08 < log(10000) < 9.36`, i.e. `2.27 < log(10) < 2.34` (exact `log(10) = 2.302585`)!
  --    Look how huge the margin on `log(10)` is (`±0.035`)!
  --    Let's check `k = 128` for `log(10)`:
  --    - Lower bound `228 / 100 < log(10)` (`2.28 < 2.302585`):
  --      `u = 228 / 12800`: `2.28 + 2.28^2 / 256 = 2.28 + 0.0203 = 2.3003 < 2.302585`? Close! Use `227 / 100 = 2.27`:
  --      `2.27 + 2.27^2 / 256 = 2.2901 < 2.302585`! And `4 * 2.27 = 9.08 > 9.0778`!
  --      Even better, use `2275 / 1000 = 2.275`: `4 * 2.275 = 9.10 > 9.0778`, and `2.275 + 2.275^2/256 = 2.2952 < 2.302585`!
  --    - Upper bound `log(10) < 233 / 100` (`2.33 > 2.302585`):
  --      `u = 233 / 12800`: `2.33 - 2.33^2 / 256 = 2.33 - 0.0212 = 2.3088 > 2.302585`!
  --      And `4 * 2.33 = 9.32 < 9.3650`!
  -- That uses ONLY `Real.add_one_lt_exp` + `pow` + `norm_num`! Zero Taylor series machinery needed!
  have h_pow_exp_lb : ∀ (u : ℝ) (m : ℕ), u ≠ 0 → 0 ≤ 1 + u → 0 < m → (1 + u) ^ m < Real.exp ((m : ℝ) * u) := by
    intro u m hu h1u hm
    have h1 : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp hu]
    have hpow : (1 + u) ^ m < (Real.exp u) ^ m := pow_lt_pow_left₀ h1 h1u (Nat.ne_of_gt hm)
    rw [← Real.exp_nat_mul] at hpow
    exact hpow
  have h_pow_exp_ub : ∀ (u : ℝ) (m : ℕ), 0 < u → u < 1 → 0 < m → Real.exp ((m : ℝ) * u) < ((1 - u)⁻¹) ^ m := by
    intro u m hu0 hu1 hm
    have h1 : 1 - u < Real.exp (-u) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hu0))
      linarith
    rw [Real.exp_neg] at h1
    have h1u_pos : 0 < 1 - u := by linarith
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hinv : Real.exp u < (1 - u)⁻¹ := by
      have hm1 : (1 - u) * Real.exp u < (Real.exp u)⁻¹ * Real.exp u :=
        mul_lt_mul_of_pos_right h1 hexp_pos
      rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hm1
      rw [← one_div, lt_div_iff₀' h1u_pos]
      exact hm1
    have hpow : (Real.exp u) ^ m < ((1 - u)⁻¹) ^ m :=
      pow_lt_pow_left₀ hinv (le_of_lt hexp_pos) (Nat.ne_of_gt hm)
    rw [← Real.exp_nat_mul] at hpow
    exact hpow
  have hlog17_8_ub : Real.log (17 / 8 : ℝ) < 757 / 1000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep := h_pow_exp_lb (757 / 128000 : ℝ) 128 (by norm_num) (by norm_num) (by norm_num)
    have hmul : ((128 : ℕ) : ℝ) * (757 / 128000 : ℝ) = 757 / 1000 := by norm_num
    rw [hmul] at hstep
    have hrat : (17 / 8 : ℝ) < (1 + 757 / 128000 : ℝ) ^ 128 := by norm_num
    exact lt_trans hrat hstep
  have hlog17_8_lb : (751 / 1000 : ℝ) < Real.log (17 / 8 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hstep := h_pow_exp_ub (751 / 128000 : ℝ) 128 (by norm_num) (by norm_num) (by norm_num)
    have hmul : ((128 : ℕ) : ℝ) * (751 / 128000 : ℝ) = 751 / 1000 := by norm_num
    rw [hmul] at hstep
    have hrat : (((1 : ℝ) - 751 / 128000)⁻¹) ^ 128 < (17 / 8 : ℝ) := by norm_num
    exact lt_trans hstep hrat
  have hlog10_lb : (2275 / 1000 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hstep := h_pow_exp_ub (2275 / 128000 : ℝ) 128 (by norm_num) (by norm_num) (by norm_num)
    have hmul : ((128 : ℕ) : ℝ) * (2275 / 128000 : ℝ) = 2275 / 1000 := by norm_num
    rw [hmul] at hstep
    have hrat : (((1 : ℝ) - 2275 / 128000)⁻¹) ^ 128 < (10 : ℝ) := by norm_num
    exact lt_trans hstep hrat
  have hlog10_ub : Real.log 10 < (233 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep := h_pow_exp_lb (233 / 12800 : ℝ) 128 (by norm_num) (by norm_num) (by norm_num)
    have hmul : ((128 : ℕ) : ℝ) * (233 / 12800 : ℝ) = 233 / 100 := by norm_num
    rw [hmul] at hstep
    have hrat : (10 : ℝ) < (1 + 233 / 12800 : ℝ) ^ 128 := by norm_num
    exact lt_trans hrat hstep
  have hlog10000_eq : Real.log (10000 : ℝ) = 4 * Real.log 10 := by
    have h10k : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h10k, Real.log_pow]
    norm_num
  have hIv2_eval : cramer_rate_Iv2 (4 / 5) 1 (3 / 10) 1 =
      (1 / 2 : ℝ) * Real.log (17 / 8 : ℝ) - (9 / 34 : ℝ) + (225 / 2312 : ℝ) := by
    unfold cramer_rate_Iv2
    norm_num
  have hIv2_pos : 0 < cramer_rate_Iv2 (4 / 5) 1 (3 / 10) 1 := by
    rw [hIv2_eval]; linarith [hlog17_8_lb]
  have h_l2_gt_43 : (43 : ℝ) < quenched_horizon_l2 (4 / 5) 1 (3 / 10) 1 10000 10000 := by
    unfold quenched_horizon_l2
    rw [lt_div_iff₀ hIv2_pos, hlog10000_eq, hIv2_eval]
    linarith [hlog17_8_ub, hlog10_lb]
  have h_l2_lt_45 : quenched_horizon_l2 (4 / 5) 1 (3 / 10) 1 10000 10000 < (45 : ℝ) := by
    unfold quenched_horizon_l2
    rw [div_lt_iff₀ hIv2_pos, hlog10000_eq, hIv2_eval]
    linarith [hlog17_8_lb, hlog10_ub]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
         hM_995, hM_092, ⟨hgcrit_gt_092, hgcrit_lt_995⟩, ⟨h_l2_gt_43, h_l2_lt_45⟩⟩

/-! ## Section 7. Master Statement of Theorem 1 (`thm01_main_c2_horizon_theorem.tex`) -/

/-- **Theorem 1 (Master Origin `C^2` Non-Differentiability & Finite-Sample Quenched Horizon Theorem)**
    (`thm01_main_c2_horizon_theorem.tex`):
    Combines all three clauses `(i)`, `(ii)`, and `(iii)` into a single self-contained formal statement:
    - **(i)** Under `gamma in (0, 1)`, `2 * sig_mu^2 - sig_pi^2 > 0`, `N_act >= 1`:
      `M(1; tau) = gamma < 1`, and `M(2; tau) > 1` (`<-> gamma > gamma_crit(tau)`) implies the existence
      and uniqueness of `kappa in (1, 2)` such that `M(kappa; tau) = 1`;
    - **(ii)** For that unique `kappa in (1, 2)` and any scale `c > 0`, the origin Tauberian cusp
      `Psi_infty(k) = -c * |k|^kappa` is everywhere `C^{1, kappa-1}` differentiable with `Psi'_infty(0) = 0`,
      while its symmetric second difference quotient diverges `lim_{h -> 0^+} D_2 Psi_infty(0; h) = -infinity`
      and `Psi_infty` has NO second derivative at `0` (`notin C^2(0)`);
    - **(iii)** The exact Cramér rate `I(v_2) = 2 * Lambda'(2; tau) - Lambda(2; tau)` is strictly positive,
      `R * exp(-t * I(v_2)) < 1 <-> t > ell_{*,2}(R) = log R / I(v_2)`, and `ell_{*,2}(R)` is strictly
      invariant with respect to feature width `N >= 1`. -/
theorem week3_main_theorem1_origin_c2_nondiff_and_quenched_horizon
    (gamma sig_pi sig_mu tau R_ens c : ℝ) (N_act N1 N2 : ℕ)
    (hgam0 : 0 < gamma) (hgam1 : gamma < 1)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hD2 : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hR : 1 < R_ens) (hc : 0 < c)
    (hN_act : 1 ≤ N_act) (_hN1 : 1 ≤ N1) (_hN2 : 1 ≤ N2)
    (hM2 : 1 < mellin_M gamma sig_pi sig_mu tau N_act 2) :
    -- Clause (i): M(1; tau) = gamma < 1, gamma > gamma_crit(tau), and unique kappa in (1, 2) with M(kappa; tau) = 1
    (mellin_M gamma sig_pi sig_mu tau N_act 1 = gamma ∧
     gamma_crit sig_pi sig_mu tau N_act < gamma ∧
     (∃! kappa : ℝ, (1 < kappa ∧ kappa < 2) ∧ mellin_M gamma sig_pi sig_mu tau N_act kappa = 1)) ∧
    -- Clause (ii): For every kappa with (1 < kappa < 2) & M(kappa) = 1, Psi_infty in C^{1, kappa-1}(0) \ C^2(0)
    (∀ kappa : ℝ, 1 < kappa ∧ kappa < 2 →
      HasDerivAt (cgf_origin_cusp c kappa) 0 0 ∧
      Filter.Tendsto (symm_second_diff_quot_origin (cgf_origin_cusp c kappa))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot ∧
      (¬ ∃ L : ℝ, HasDerivAt (cgf_origin_cusp_deriv c kappa) L 0)) ∧
    -- Clause (iii): Strict positivity of I(v_2), horizon threshold equivalence, and feature-width N invariance
    (0 < cramer_rate_Iv2 sig_pi sig_mu tau N_act ∧
     (∀ t : ℝ, R_ens * Real.exp (-t * cramer_rate_Iv2 sig_pi sig_mu tau N_act) < 1 ↔
       quenched_horizon_l2 sig_pi sig_mu tau N_act R_ens N1 < t) ∧
     quenched_horizon_l2 sig_pi sig_mu tau N_act R_ens N1 =
       quenched_horizon_l2 sig_pi sig_mu tau N_act R_ens N2) := by
  have hstep1 := week3_thm_step1_general_p_mellin_and_supercritical_switch
    0 tau sig_mu sig_pi 1 gamma N_act hspi hsmu hD2 hgam0 hgam1
  have h_nondeg : sig_mu ≠ sig_pi ∨ tau ≠ 0 := by
    by_contra h_both
    push_neg at h_both
    rcases h_both with ⟨hs_eq, htau0⟩
    have hM2_val : mellin_M gamma sig_pi sig_mu tau N_act 2 = gamma ^ 2 := by
      rw [hstep1.2.2.1, hs_eq, htau0]
      have hD2_sp : 2 * sig_pi ^ 2 - sig_pi ^ 2 = sig_pi ^ 2 := by ring
      rw [hD2_sp, Real.sqrt_sq (le_of_lt hspi)]
      have hdiv1 : sig_pi ^ 2 / (sig_pi * sig_pi) = 1 := by
        have hsp_ne : sig_pi ≠ 0 := ne_of_gt hspi
        field_simp; ring
      have h0div : (0 : ℝ) ^ 2 / sig_pi ^ 2 = 0 := by simp
      rw [hdiv1, one_pow, h0div, Real.exp_zero]
      ring
    have hgam2_lt1 : gamma ^ 2 < 1 := by nlinarith [hgam0, hgam1]
    linarith [hM2, hM2_val, hgam2_lt1]
  have hIv2_pos : 0 < cramer_rate_Iv2 sig_pi sig_mu tau N_act :=
    cramer_rate_Iv2_pos sig_pi sig_mu tau N_act hN_act hspi hsmu hD2 h_nondeg
  refine ⟨⟨hstep1.2.1.2.2, hstep1.2.2.2.2.mp (hstep1.2.2.2.1.mpr hM2),
          week3_thm01_item1_unique_kappa_in_open_interval_1_2 gamma sig_pi sig_mu tau N_act
            hN_act hspi hsmu hD2 hgam0 hgam1 hM2⟩,
          ?_, ⟨hIv2_pos, ?_, rfl⟩⟩
  · rintro kappa ⟨hk1, hk2⟩
    have hs2 := week3_thm_step2_origin_cusp_c1_differentiable_not_c2 c kappa hc hk1 hk2
    have hs2b := week3_thm_step2b_global_c1_holder_and_no_second_deriv_at_zero c kappa hc hk1 hk2
    exact ⟨hs2.2.2.2.1, hs2.2.2.2.2.2, hs2b.2.2⟩
  · intro t
    unfold quenched_horizon_l2
    exact (week3_thm_step3_cramer_rate_Iv2_and_horizon_equivalence
      gamma sig_pi sig_mu tau R_ens t N_act hspi hD2).2.2.2 hR hIv2_pos

end V0032DMFT
