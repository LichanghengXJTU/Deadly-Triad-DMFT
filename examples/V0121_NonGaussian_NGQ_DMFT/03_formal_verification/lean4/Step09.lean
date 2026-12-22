import DMFTFoundations

noncomputable section

namespace V0121Cert

open DMFTFoundations

theorem v0121_ngq_step09_compact_measure_pole_elimination
    (Q B : ℕ) (m_pi m_mu0 sig_pi sig_mu0 a0 Lval : ℝ)
    (w : ℕ → ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hL : 0 < Lval)
    (hw : sumN Q w = 1) :
    ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
    (1 / (1 - 1 / 4) - Lval / ((1 - 1 / 4) * Lval + 1 / 4)
      = (1 / 4) / ((1 - 1 / 4) * ((1 - 1 / 4) * Lval + 1 / 4))) ∧
    (0 < (1 / 4 : ℝ) / ((1 - 1 / 4) * ((1 - 1 / 4) * Lval + 1 / 4))) ∧
    (0 < Lval / ((1 - 1 / 4) * Lval + 1 / 4) ∧
      Lval / ((1 - 1 / 4) * Lval + 1 / 4) ≤ 4 / 3) ∧
    (0 < rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0 ∧
      rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0 ≤ 4 / 3) ∧
    (mu_mix_pdf (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0 *
        rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0
      = gauss_pdf m_pi sig_pi a0 ∧
      mu_mix_pdf (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0 *
        (rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0) ^ 2
      ≤ (1 / (1 - 1 / 4)) * gauss_pdf m_pi sig_pi a0) ∧
    ((rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0) ^ (2 * B)
      ≤ (4 / 3) ^ (2 * B)) ∧
    (sumN Q (fun q => w q *
        (rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0) ^ 2)
      ≤ 16 / 9) ∧
    (sumN Q w = 1) := by
  let rho : ℝ := rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a0
  have h34val : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have h34_ne : (1 : ℝ) - 1 / 4 ≠ 0 := by norm_num
  have h34_pos : 0 < (1 : ℝ) - 1 / 4 := by norm_num
  have hden_pos : 0 < (1 - (1 / 4 : ℝ)) * Lval + 1 / 4 := by
    rw [h34val]
    nlinarith [hL]
  have hden_ne : (1 - (1 / 4 : ℝ)) * Lval + 1 / 4 ≠ 0 := ne_of_gt hden_pos
  have hcanon : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  let R : ℝ := Lval / ((1 - (1 / 4 : ℝ)) * Lval + 1 / 4)
  have hR_pos : 0 < R := by
    dsimp [R]
    exact div_pos hL hden_pos
  have hR_le : R ≤ 4 / 3 := by
    dsimp [R]
    rw [div_le_iff₀ hden_pos]
    rw [h34val]
    nlinarith [hL]
  have hpole :
      1 / (1 - (1 / 4 : ℝ)) - Lval / ((1 - (1 / 4 : ℝ)) * Lval + 1 / 4)
        = (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * ((1 - (1 / 4 : ℝ)) * Lval + 1 / 4)) := by
    field_simp [h34_ne, hden_ne]
    ring
  have hpole_pos :
      0 < (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * ((1 - (1 / 4 : ℝ)) * Lval + 1 / 4)) := by
    exact div_pos (by norm_num) (mul_pos h34_pos hden_pos)
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a0
    (by norm_num) (by norm_num) hspi hsmu0
  dsimp only at h43
  rcases h43 with ⟨_hrho_rep, hrest⟩
  rcases hrest with ⟨hrho_bounds, hrest⟩
  rcases hrest with ⟨hcanon43, hprod⟩
  rcases hrho_bounds with ⟨hrho_pos_raw, hrho_le_raw⟩
  rcases hprod with ⟨hmu_eq, hmu_ineq⟩
  have hrho_pos : 0 < rho := hrho_pos_raw
  have hrho_le : rho ≤ 4 / 3 := by
    rw [hcanon43] at hrho_le_raw
    exact hrho_le_raw
  have hpow : rho ^ (2 * B) ≤ (4 / 3 : ℝ) ^ (2 * B) := by
    exact pow_le_pow_left₀ (le_of_lt hrho_pos) hrho_le (2 * B)
  have hweighted :
      sumN Q (fun q => w q * rho ^ 2) ≤ (16 / 9 : ℝ) := by
    calc
      sumN Q (fun q => w q * rho ^ 2) = sumN Q w * rho ^ 2 := by
        exact sumN_scale_r Q (rho ^ 2) w
      _ = rho ^ 2 := by
        rw [hw]
        ring
      _ ≤ ((4 / 3 : ℝ)) ^ 2 := by
        exact pow_le_pow_left₀ (le_of_lt hrho_pos) hrho_le 2
      _ = (16 / 9 : ℝ) := by norm_num
  refine ⟨hcanon, hpole, hpole_pos, ⟨hR_pos, hR_le⟩,
    ⟨hrho_pos, hrho_le⟩, ⟨hmu_eq, hmu_ineq⟩, hpow, hweighted, hw⟩

end V0121Cert
