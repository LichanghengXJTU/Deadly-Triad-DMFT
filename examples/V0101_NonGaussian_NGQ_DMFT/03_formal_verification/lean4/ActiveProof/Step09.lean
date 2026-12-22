import DMFTFoundations

noncomputable section

namespace V0101Cert

open DMFTFoundations

theorem v0101_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) (Q : Vec)
    (hcanon : eps = 1 / 4) (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQ : ∀ i, i < N → 0 ≤ Q i) :
    let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
    let pi_val := gauss_pdf m_pi sig_pi a
    let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
    let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
    (rho_val = rho_mix_rational eps L_ratio) ∧
    (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
    (0 ≤ 1 / (1 - eps) - rho_val) ∧
    (1 / (1 - eps) = (4 / 3 : ℝ)) ∧
    (mu_val * rho_val = pi_val) ∧
    (mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) ∧
    (sumN N (fun i => Q i * (mu_val * rho_val)) =
      sumN N (fun i => Q i * pi_val)) ∧
    (sumN N (fun i => Q i * (mu_val * (rho_val ^ 2))) ≤
      (1 / (1 - eps)) * sumN N (fun i => Q i * pi_val)) ∧
    ((1 / (1 - eps)) ^ (2 * B) = ((4 / 3 : ℝ) ^ (2 * B))) := by
  let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
  let pi_val := gauss_pdf m_pi sig_pi a
  let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
  change
    (rho_val = rho_mix_rational eps L_ratio) ∧
    (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
    (0 ≤ 1 / (1 - eps) - rho_val) ∧
    (1 / (1 - eps) = (4 / 3 : ℝ)) ∧
    (mu_val * rho_val = pi_val) ∧
    (mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) ∧
    (sumN N (fun i => Q i * (mu_val * rho_val)) =
      sumN N (fun i => Q i * pi_val)) ∧
    (sumN N (fun i => Q i * (mu_val * (rho_val ^ 2))) ≤
      (1 / (1 - eps)) * sumN N (fun i => Q i * pi_val)) ∧
    ((1 / (1 - eps)) ^ (2 * B) = ((4 / 3 : ℝ) ^ (2 * B)))
  have heps0 : 0 < eps := by
    rw [hcanon]
    norm_num
  have heps1 : eps < 1 := by
    rw [hcanon]
    norm_num
  have heq := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  dsimp only at heq
  rcases heq with ⟨h1, hrest1⟩
  rcases hrest1 with ⟨hBC, hrest2⟩
  rcases hrest2 with ⟨hC43, hDpair⟩
  rcases hDpair with ⟨hmu_eq, hmu_sq⟩
  have hdiff : 0 ≤ 1 / (1 - eps) - rho_val := by
    linarith [hBC.2]
  have hcanon_eq : 1 / (1 - eps) = (4 / 3 : ℝ) := by
    rw [hcanon]
    exact hC43
  have hweighted_eq :
      sumN N (fun i => Q i * (mu_val * rho_val)) =
        sumN N (fun i => Q i * pi_val) := by
    apply sumN_ext
    intro i hi
    rw [hmu_eq]
  have hsumN_mono :
      ∀ (n : ℕ) (f g : ℕ → ℝ),
        (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g hfg
        simp [sumN]
    | succ n ih =>
        intro f g hfg
        have hprev : sumN n f ≤ sumN n g :=
          ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
        have hlast : f n ≤ g n :=
          hfg n (Nat.lt_succ_self n)
        simp [sumN]
        linarith
  have hpoint :
      ∀ i, i < N →
        Q i * (mu_val * (rho_val ^ 2)) ≤
          (1 / (1 - eps)) * (Q i * pi_val) := by
    intro i hi
    calc
      Q i * (mu_val * (rho_val ^ 2))
          ≤ Q i * ((1 / (1 - eps)) * pi_val) :=
            mul_le_mul_of_nonneg_left hmu_sq (hQ i hi)
      _ = (1 / (1 - eps)) * (Q i * pi_val) := by ring
  have hweighted_sq_le :
      sumN N (fun i => Q i * (mu_val * (rho_val ^ 2))) ≤
        (1 / (1 - eps)) * sumN N (fun i => Q i * pi_val) := by
    have hsum := hsumN_mono N
      (fun i => Q i * (mu_val * (rho_val ^ 2)))
      (fun i => (1 / (1 - eps)) * (Q i * pi_val))
      hpoint
    rw [sumN_scale_l N (1 / (1 - eps)) (fun i => Q i * pi_val)] at hsum
    exact hsum
  have hpow :
      (1 / (1 - eps)) ^ (2 * B) = (4 / 3 : ℝ) ^ (2 * B) := by
    rw [hcanon_eq]
  refine ⟨h1, hBC, hdiff, hcanon_eq, hmu_eq, hmu_sq, hweighted_eq, hweighted_sq_le, hpow⟩

end V0101Cert
