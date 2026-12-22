import DMFTFoundations

noncomputable section

namespace V0096Cert

open DMFTFoundations

theorem v0096_ngq_step09_compact_measure_pole_elimination
    (Q B : ℕ)
    (eps m_pi m_mu0 sig_pi sig_mu0 a gamma Lval : ℝ)
    (weights rhoSeq : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hL : 0 < Lval)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hw : ∀ i, i < Q → 0 ≤ weights i)
    (hrhoSeq : ∀ i, i < Q → 0 < rhoSeq i ∧ rhoSeq i ≤ 1 / (1 - eps)) :
    (0 < (1 - eps) * Lval + eps) ∧
    (eps < (1 - eps) * Lval + eps) ∧
    (0 < Lval / ((1 - eps) * Lval + eps)) ∧
    (Lval / ((1 - eps) * Lval + eps) ≤ 1 / (1 - eps)) ∧
    (1 / (1 - eps) - Lval / ((1 - eps) * Lval + eps) =
      eps / ((1 - eps) * ((1 - eps) * Lval + eps))) ∧
    (0 < eps / ((1 - eps) * ((1 - eps) * Lval + eps))) ∧
    (eps = 1 / 4 → 0 < Lval / ((1 - eps) * Lval + eps) ∧
      Lval / ((1 - eps) * Lval + eps) ≤ 4 / 3) ∧
    ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      rho_mix_rational eps
        (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))) ∧
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) ∧
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ≤ 1 / (1 - eps)) ∧
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) ≤
      (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a) ∧
    (sumN Q (fun i => weights i * rhoSeq i ^ 2) ≤
      (1 / (1 - eps)) ^ 2 * sumN Q weights) ∧
    (gamma ^ 2 * (Lval / ((1 - eps) * Lval + eps)) ≤
      gamma ^ 2 / (1 - eps)) ∧
    (((1 : ℝ) / (1 - 1 / 4)) ^ (2 * B) = (4 / 3 : ℝ) ^ (2 * B)) := by
  have h1eps : 0 < 1 - eps := by linarith
  have h1eps_ne : 1 - eps ≠ 0 := ne_of_gt h1eps
  let den : ℝ := (1 - eps) * Lval + eps
  have hprod_pos : 0 < (1 - eps) * Lval := mul_pos h1eps hL
  have hden : 0 < den := by
    dsimp [den]
    exact add_pos hprod_pos heps0
  have hden_ne : den ≠ 0 := ne_of_gt hden
  have heps_lt_den : eps < den := by
    dsimp [den]
    linarith [hprod_pos]
  let rho : ℝ := Lval / den
  have hrho_pos : 0 < rho := div_pos hL hden
  have hden_ge_base : (1 - eps) * Lval ≤ den := by
    dsimp [den]
    linarith [heps0]
  have hinv_pos : 0 < 1 / (1 - eps) := div_pos zero_lt_one h1eps
  have hbound_mul : Lval ≤ den * (1 / (1 - eps)) := by
    have hm := mul_le_mul_of_nonneg_right hden_ge_base (le_of_lt hinv_pos)
    have hcancel : (1 - eps) * (1 / (1 - eps)) = 1 := by
      rw [one_div, mul_inv_cancel₀ h1eps_ne]
    have hleft : ((1 - eps) * Lval) * (1 / (1 - eps)) = Lval := by
      calc
        ((1 - eps) * Lval) * (1 / (1 - eps))
            = Lval * ((1 - eps) * (1 / (1 - eps))) := by ring
        _ = Lval * 1 := by rw [hcancel]
        _ = Lval := by ring
    rw [hleft] at hm
    exact hm
  have hrho_le : rho ≤ 1 / (1 - eps) := by
    dsimp [rho]
    apply (div_le_iff₀ hden).2
    have hbound' : Lval ≤ (1 / (1 - eps)) * den := by
      rw [mul_comm]
      exact hbound_mul
    exact hbound'
  have hgap : 1 / (1 - eps) - rho = eps / ((1 - eps) * den) := by
    dsimp [rho]
    field_simp [h1eps_ne, hden_ne]
    dsimp [den]
    ring
  have hgap_pos : 0 < eps / ((1 - eps) * den) :=
    div_pos heps0 (mul_pos h1eps hden)
  have h43raw := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  dsimp only at h43raw
  rcases h43raw with ⟨h43rho, h43rest1⟩
  rcases h43rest1 with ⟨h43bounds, h43rest2⟩
  rcases h43bounds with ⟨h43pos, h43le⟩
  rcases h43rest2 with ⟨h43canon, h43mass⟩
  rcases h43mass with ⟨h43mass_eq, h43mass_le⟩
  have hquarter : eps = 1 / 4 → 0 < rho ∧ rho ≤ 4 / 3 := by
    intro he
    constructor
    · exact hrho_pos
    · have h := hrho_le
      rw [he] at h
      rw [h43canon] at h
      exact h
  have hsplit : ∀ (n : ℕ) (f : ℕ → ℝ), sumN (n + 1) f = sumN n f + f n := by
    intro n f
    simp [sumN, add_comm]
  have hsum_le : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g _
        have h01 : sumN 0 f = sumN 0 g := by
          have hf0 : sumN 0 f = 0 := by
            have hext := sumN_ext 0 f (fun _ => 0) (by
              intro i hi
              exact False.elim (Nat.not_lt_zero i hi))
            exact hext.trans (sumN_zero 0)
          have hg0 : sumN 0 g = 0 := by
            have hext := sumN_ext 0 g (fun _ => 0) (by
              intro i hi
              exact False.elim (Nat.not_lt_zero i hi))
            exact hext.trans (sumN_zero 0)
          rw [hf0, hg0]
        exact le_of_eq h01
    | succ n ih =>
        intro f g hfg
        rw [hsplit n f, hsplit n g]
        have hprev : sumN n f ≤ sumN n g :=
          ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
        have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
        linarith
  have hterm : ∀ i, i < Q →
      weights i * rhoSeq i ^ 2 ≤ weights i * (1 / (1 - eps)) ^ 2 := by
    intro i hi
    have hri := hrhoSeq i hi
    have hwi := hw i hi
    have hCpos : 0 < 1 / (1 - eps) := div_pos zero_lt_one h1eps
    have hsq : rhoSeq i ^ 2 ≤ (1 / (1 - eps)) ^ 2 := by
      have hdiff : 0 ≤ 1 / (1 - eps) - rhoSeq i := by linarith [hri.2]
      have hsum0 : 0 ≤ rhoSeq i + 1 / (1 - eps) := by linarith [hri.1, hCpos]
      have hprod : 0 ≤ (1 / (1 - eps) - rhoSeq i) *
          (rhoSeq i + 1 / (1 - eps)) := mul_nonneg hdiff hsum0
      nlinarith [hprod]
    exact mul_le_mul_of_nonneg_left hsq hwi
  have hsum_bound := hsum_le Q
    (fun i => weights i * rhoSeq i ^ 2)
    (fun i => weights i * (1 / (1 - eps)) ^ 2)
    hterm
  have hsum_const :
      sumN Q (fun i => weights i * (1 / (1 - eps)) ^ 2) =
        (1 / (1 - eps)) ^ 2 * sumN Q weights := by
    rw [sumN_scale_r Q ((1 / (1 - eps)) ^ 2) weights]
    ring
  have hweighted :
      sumN Q (fun i => weights i * rhoSeq i ^ 2) ≤
        (1 / (1 - eps)) ^ 2 * sumN Q weights := by
    calc
      sumN Q (fun i => weights i * rhoSeq i ^ 2)
          ≤ sumN Q (fun i => weights i * (1 / (1 - eps)) ^ 2) := hsum_bound
      _ = (1 / (1 - eps)) ^ 2 * sumN Q weights := hsum_const
  have hgamma_bound : gamma ^ 2 * rho ≤ gamma ^ 2 / (1 - eps) := by
    have hgmul := mul_le_mul_of_nonneg_left hrho_le (sq_nonneg gamma)
    calc
      gamma ^ 2 * rho ≤ gamma ^ 2 * (1 / (1 - eps)) := hgmul
      _ = gamma ^ 2 / (1 - eps) := by rw [one_div, div_eq_mul_inv]
  have hpow : ((1 : ℝ) / (1 - 1 / 4)) ^ (2 * B) = (4 / 3 : ℝ) ^ (2 * B) := by
    rw [h43canon]
  refine ⟨hden, heps_lt_den, hrho_pos, hrho_le, hgap, hgap_pos,
    hquarter, h43canon, h43rho, h43pos, h43le, h43mass_le,
    hweighted, hgamma_bound, hpow⟩

end V0096Cert
