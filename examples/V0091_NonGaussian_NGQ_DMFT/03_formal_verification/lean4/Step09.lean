import DMFTFoundations

noncomputable section

namespace V0091Cert

open DMFTFoundations

theorem v0091_ngq_step09_compact_measure_pole_elimination
    (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (N : ℕ) (a Q : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQ : ∀ i, i < N → 0 ≤ Q i) :
    let rho : ℕ → ℝ := fun i =>
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)
    let C : ℝ := 1 / (1 - eps)
    (∀ i, i < N → 0 < rho i ∧ rho i ≤ C) ∧
    (∀ L : ℝ, 0 ≤ L →
      eps ≤ (1 - eps) * L + eps ∧ 0 < (1 - eps) * L + eps) ∧
    ((1 : ℝ) / (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)) ∧
    (((1 : ℝ) / (1 - (1 / 4 : ℝ))) ^ 4 = ((4 / 3 : ℝ) ^ 4)) ∧
    sumN N (fun i => Q i * rho i) ≤ C * sumN N Q := by
  dsimp only
  have hpoint : ∀ i, i < N →
      0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i) ∧
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i) ≤
        1 / (1 - eps) := by
    intro i hi
    have hi43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i) heps0 heps1 hspi hsmu0
    exact hi43.2.1
  have hpole : ∀ L : ℝ, 0 ≤ L →
      eps ≤ (1 - eps) * L + eps ∧ 0 < (1 - eps) * L + eps := by
    intro L hL
    have hnonneg : 0 ≤ 1 - eps := by linarith
    have hmul : 0 ≤ (1 - eps) * L := mul_nonneg hnonneg hL
    constructor
    · linarith
    · linarith
  have hcanon43 : (1 : ℝ) / (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ) := by
    have h43_0 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a 0) heps0 heps1 hspi hsmu0
    exact h43_0.2.2.1
  have hcanonPow :
      (((1 : ℝ) / (1 - (1 / 4 : ℝ))) ^ 4 = ((4 / 3 : ℝ) ^ 4)) := by
    rw [hcanon43]
  have hsum_mono : ∀ (n : ℕ) (f g : ℕ → ℝ),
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
        have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
        simp only [sumN]
        linarith
  have hweighted :
      sumN N (fun i => Q i *
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i))
      ≤ sumN N (fun i => Q i * (1 / (1 - eps))) := by
    apply hsum_mono
    intro i hi
    have hi43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i) heps0 heps1 hspi hsmu0
    exact mul_le_mul_of_nonneg_left hi43.2.1.2 (hQ i hi)
  have hweightedFinal :
      sumN N (fun i => Q i *
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i))
      ≤ (1 / (1 - eps)) * sumN N Q := by
    calc
      sumN N (fun i => Q i *
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i))
          ≤ sumN N (fun i => Q i * (1 / (1 - eps))) := hweighted
      _ = sumN N Q * (1 / (1 - eps)) := by
            rw [sumN_scale_r N (1 / (1 - eps)) Q]
      _ = (1 / (1 - eps)) * sumN N Q := by ring
  exact ⟨hpoint, hpole, hcanon43, hcanonPow, hweightedFinal⟩

end V0091Cert
