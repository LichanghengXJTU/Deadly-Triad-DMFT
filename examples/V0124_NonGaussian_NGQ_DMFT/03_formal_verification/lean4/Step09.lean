import DMFTFoundations

noncomputable section

namespace V0124Cert

open DMFTFoundations

def Step09_batchProd (B : ℕ) (f : ℕ → ℝ) : ℝ :=
  match B with
  | 0 => 1
  | k + 1 => Step09_batchProd k f * f k

def Step09_rho (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ) (a : ℝ) : ℝ :=
  rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a

def Step09_c (eps : ℝ) : ℝ :=
  1 / (1 - eps)

theorem v0124_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (a : ℕ → ℕ → ℝ) (Q : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1) (heps_eq : eps = 1 / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQnonneg : ∀ i, i < N → 0 ≤ Q i)
    (hQsum : sumN N Q = 1)
    (hQrho : ∀ b, b < B →
      sumN N (fun i => Q i * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b)) = 1)
    (hSumNonneg : ∀ f : ℕ → ℝ, (∀ i, i < N → 0 ≤ f i) → 0 ≤ sumN N f) :
    (∀ i b, i < N → b < B →
      0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b) ∧
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b) ≤ Step09_c eps) ∧
    (Step09_c eps = 4 / 3) ∧
    (∀ i b, i < N → b < B →
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b) =
        rho_mix_rational eps
          (likelihood_pi_over_mu0 sig_pi sig_mu0
            ((a i b) - m_pi) ((a i b) - m_mu0))) ∧
    (∀ b, b < B →
      sumN N (fun i => Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b)) ^ 2) ≤
        Step09_c eps) ∧
    (sumN N (fun i => Q i * Step09_batchProd B
      (fun b => (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b)) ^ 2)) ≤
        (Step09_c eps) ^ (2 * B)) ∧
    ((Step09_c eps) ^ (2 * B) = (4 / 3) ^ (2 * B)) := by
  let rhoFn : ℕ → ℕ → ℝ := fun i b =>
    Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a i b)
  have hcpos : 0 < Step09_c eps := by
    unfold Step09_c
    exact one_div_pos.mpr (sub_pos.mpr heps1)
  have hc_canon : Step09_c eps = 4 / 3 := by
    unfold Step09_c
    rw [heps_eq]
    norm_num
  have hRhoBounds : ∀ i b, i < N → b < B →
      0 < rhoFn i b ∧ rhoFn i b ≤ Step09_c eps := by
    intro i b hi hb
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i b) heps0 heps1 hspi hsmu0
    dsimp only at h43
    have hpair := h43.2.1
    simpa [rhoFn, Step09_rho, Step09_c] using hpair
  have hRhoRational : ∀ i b, i < N → b < B →
      rhoFn i b =
        rho_mix_rational eps
          (likelihood_pi_over_mu0 sig_pi sig_mu0
            ((a i b) - m_pi) ((a i b) - m_mu0)) := by
    intro i b hi hb
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i b) heps0 heps1 hspi hsmu0
    dsimp only at h43
    simpa [rhoFn, Step09_rho] using h43.1
  have hsum_le : ∀ (f g : ℕ → ℝ),
      (∀ i, i < N → f i ≤ g i) → sumN N f ≤ sumN N g := by
    intro f g hfg
    have hnonneg : ∀ i, i < N → 0 ≤ g i - f i := by
      intro i hi
      exact sub_nonneg.mpr (hfg i hi)
    have hsum0 : 0 ≤ sumN N (fun i => g i - f i) :=
      hSumNonneg (fun i => g i - f i) hnonneg
    have hsub : sumN N (fun i => g i - f i) = sumN N g - sumN N f :=
      sumN_minus N g f
    linarith
  have hSecond : ∀ b, b < B →
      sumN N (fun i => Q i * (rhoFn i b) ^ 2) ≤ Step09_c eps := by
    intro b hb
    have hpoint : ∀ i, i < N →
        Q i * (rhoFn i b) ^ 2 ≤ (Q i * rhoFn i b) * Step09_c eps := by
      intro i hi
      have hrb := hRhoBounds i b hi hb
      have hpos := hrb.1
      have hle := hrb.2
      have hsq : (rhoFn i b) ^ 2 ≤ rhoFn i b * Step09_c eps := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hle hpos.le
      have hq := mul_le_mul_of_nonneg_left hsq (hQnonneg i hi)
      calc
        Q i * (rhoFn i b) ^ 2 ≤ Q i * (rhoFn i b * Step09_c eps) := hq
        _ = (Q i * rhoFn i b) * Step09_c eps := by ring
    have hsum := hsum_le _ _ hpoint
    have hscale := sumN_scale_r N (Step09_c eps) (fun i => Q i * rhoFn i b)
    have hnorm : sumN N (fun i => Q i * rhoFn i b) = 1 := by
      simpa [rhoFn] using hQrho b hb
    calc
      sumN N (fun i => Q i * (rhoFn i b) ^ 2)
          ≤ sumN N (fun i => (Q i * rhoFn i b) * Step09_c eps) := hsum
      _ = (sumN N (fun i => Q i * rhoFn i b)) * Step09_c eps := hscale
      _ = 1 * Step09_c eps := by rw [hnorm]
      _ = Step09_c eps := by ring
  have hRhoSqBound : ∀ i b, i < N → b < B →
      0 < (rhoFn i b) ^ 2 ∧ (rhoFn i b) ^ 2 ≤ (Step09_c eps) ^ 2 := by
    intro i b hi hb
    have hrb := hRhoBounds i b hi hb
    have hpos := hrb.1
    have hle := hrb.2
    constructor
    · exact pow_pos hpos 2
    · have hprod : 0 ≤ (Step09_c eps - rhoFn i b) * (Step09_c eps + rhoFn i b) :=
        mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hcpos.le hpos.le)
      have heq : (Step09_c eps - rhoFn i b) * (Step09_c eps + rhoFn i b) =
          (Step09_c eps) ^ 2 - (rhoFn i b) ^ 2 := by ring
      have hdiff : 0 ≤ (Step09_c eps) ^ 2 - (rhoFn i b) ^ 2 := by
        rw [← heq]
        exact hprod
      linarith
  have hProd : ∀ i, i < N → ∀ k, k ≤ B →
      0 < Step09_batchProd k (fun b => (rhoFn i b) ^ 2) ∧
      Step09_batchProd k (fun b => (rhoFn i b) ^ 2) ≤ (Step09_c eps) ^ (2 * k) := by
    intro i hi k
    induction k with
    | zero =>
        intro hk
        constructor
        · simp [Step09_batchProd]
        · simp [Step09_batchProd]
    | succ k ih =>
        intro hk
        have hkB : k < B := Nat.lt_of_succ_le hk
        have hih := ih (Nat.le_of_lt hkB)
        have hsq := hRhoSqBound i k hi hkB
        constructor
        · have hstep : Step09_batchProd (k + 1) (fun b => (rhoFn i b) ^ 2) =
              Step09_batchProd k (fun b => (rhoFn i b) ^ 2) * (rhoFn i k) ^ 2 := by
            simp [Step09_batchProd]
          rw [hstep]
          exact mul_pos hih.1 hsq.1
        · have hstep : Step09_batchProd (k + 1) (fun b => (rhoFn i b) ^ 2) =
              Step09_batchProd k (fun b => (rhoFn i b) ^ 2) * (rhoFn i k) ^ 2 := by
            simp [Step09_batchProd]
          have hmul : Step09_batchProd k (fun b => (rhoFn i b) ^ 2) * (rhoFn i k) ^ 2 ≤
              (Step09_c eps) ^ (2 * k) * (Step09_c eps) ^ 2 :=
            mul_le_mul hih.2 hsq.2 hsq.1.le (pow_pos hcpos (2 * k)).le
          calc
            Step09_batchProd (k + 1) (fun b => (rhoFn i b) ^ 2)
                = Step09_batchProd k (fun b => (rhoFn i b) ^ 2) * (rhoFn i k) ^ 2 := hstep
            _ ≤ (Step09_c eps) ^ (2 * k) * (Step09_c eps) ^ 2 := hmul
            _ = (Step09_c eps) ^ (2 * (k + 1)) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  have hProdB : ∀ i, i < N →
      0 < Step09_batchProd B (fun b => (rhoFn i b) ^ 2) ∧
      Step09_batchProd B (fun b => (rhoFn i b) ^ 2) ≤ (Step09_c eps) ^ (2 * B) := by
    intro i hi
    exact hProd i hi B (le_refl B)
  have hPointProd : ∀ i, i < N →
      Q i * Step09_batchProd B (fun b => (rhoFn i b) ^ 2) ≤
        Q i * (Step09_c eps) ^ (2 * B) := by
    intro i hi
    exact mul_le_mul_of_nonneg_left (hProdB i hi).2 (hQnonneg i hi)
  have hsumProd := hsum_le _ _ hPointProd
  have hscaleProd := sumN_scale_r N ((Step09_c eps) ^ (2 * B)) Q
  have hProdWeighted :
      sumN N (fun i => Q i * Step09_batchProd B (fun b => (rhoFn i b) ^ 2)) ≤
        (Step09_c eps) ^ (2 * B) := by
    calc
      sumN N (fun i => Q i * Step09_batchProd B (fun b => (rhoFn i b) ^ 2))
          ≤ sumN N (fun i => Q i * (Step09_c eps) ^ (2 * B)) := hsumProd
      _ = sumN N Q * (Step09_c eps) ^ (2 * B) := hscaleProd
      _ = (Step09_c eps) ^ (2 * B) := by rw [hQsum]; ring
  have hPowerCanon : (Step09_c eps) ^ (2 * B) = (4 / 3) ^ (2 * B) := by
    rw [hc_canon]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rhoFn] using hRhoBounds
  · exact hc_canon
  · simpa [rhoFn] using hRhoRational
  · simpa [rhoFn] using hSecond
  · simpa [rhoFn] using hProdWeighted
  · exact hPowerCanon

end V0124Cert
