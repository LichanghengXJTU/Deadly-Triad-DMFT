import DMFTFoundations

noncomputable section

namespace V0102Cert

open DMFTFoundations

abbrev Step09_c (eps : ℝ) : ℝ := 1 / (1 - eps)

abbrev Step09_rho (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun i => rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)

abbrev Step09_pi (m_pi sig_pi : ℝ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun i => gauss_pdf m_pi sig_pi (a i)

abbrev Step09_mu (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun i => mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a i)

private theorem Step09_sumN_le (n : ℕ) (f g : ℕ → ℝ)
    (hfg : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero =>
      simp [sumN]
  | succ n ih =>
      have hprev : sumN n f ≤ sumN n g :=
        ih (fun i hi => hfg i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
      have hf : sumN (Nat.succ n) f = sumN n f + f n := by
        simp only [sumN]
      have hg : sumN (Nat.succ n) g = sumN n g + g n := by
        simp only [sumN]
      rw [hf, hg]
      linarith

theorem v0102_ngq_step09_compact_measure_pole_elimination
    (Q B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (a w : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hw : ∀ i, i < Q → 0 ≤ w i) :
    0 < Step09_c eps ∧
    (∀ i, i < Q →
      0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i ∧
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i ≤ Step09_c eps) ∧
    (∀ i, i < Q →
      Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
        (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2 ≤
      Step09_c eps * Step09_pi m_pi sig_pi a i) ∧
    (sumN Q (fun i => w i *
        (Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
          (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2)) ≤
      Step09_c eps * sumN Q (fun i => w i * Step09_pi m_pi sig_pi a i)) ∧
    ((1 : ℝ) / (1 - (1 / 4 : ℝ)) = (4 : ℝ) / 3) ∧
    ((Step09_c (1 / 4 : ℝ)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B)) := by
  have hCore : ∀ i, i < Q →
      (0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i ∧
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i ≤ Step09_c eps) ∧
      (Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
          (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2 ≤
        Step09_c eps * Step09_pi m_pi sig_pi a i) := by
    intro i hi
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i) heps0 heps1 hspi hsmu0
    dsimp only at h43
    constructor
    · simpa [Step09_rho, Step09_c] using h43.2.1
    · simpa [Step09_mu, Step09_rho, Step09_pi, Step09_c] using h43.2.2.2.2
  constructor
  · dsimp [Step09_c]
    have hden : 0 < 1 - eps := by linarith
    exact div_pos zero_lt_one hden
  · constructor
    · intro i hi
      exact (hCore i hi).1
    · constructor
      · intro i hi
        exact (hCore i hi).2
      · constructor
        · have hpoint : ∀ i, i < Q →
              w i * (Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
                  (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2) ≤
                Step09_c eps * (w i * Step09_pi m_pi sig_pi a i) := by
            intro i hi
            have hprod := (hCore i hi).2
            have hnonneg : 0 ≤ w i := hw i hi
            have hmul := mul_le_mul_of_nonneg_left hprod hnonneg
            have hrearr :
                w i * (Step09_c eps * Step09_pi m_pi sig_pi a i) =
                  Step09_c eps * (w i * Step09_pi m_pi sig_pi a i) := by
              ring
            rwa [hrearr] at hmul
          have hsum := Step09_sumN_le Q
            (fun i => w i * (Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
                (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2))
            (fun i => Step09_c eps * (w i * Step09_pi m_pi sig_pi a i))
            hpoint
          have hscale := sumN_scale_l Q (Step09_c eps)
            (fun i => w i * Step09_pi m_pi sig_pi a i)
          rw [hscale] at hsum
          exact hsum
        · constructor
          · norm_num
          · have hc : Step09_c (1 / 4 : ℝ) = (4 : ℝ) / 3 := by
              dsimp [Step09_c]
              norm_num
            rw [hc]

end V0102Cert
