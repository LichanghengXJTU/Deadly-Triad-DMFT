import DMFTFoundations

noncomputable section

namespace V0115Cert

open DMFTFoundations

theorem v0115_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (m_pi m_mu0 sig_pi sig_mu0 a mD mtau s_t a_d b_d : ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val := gauss_pdf m_pi sig_pi a
     let mu_val := mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
     (rho_val = rho_mix_rational (1 / 4 : ℝ) L_ratio) ∧
       (0 < rho_val ∧ rho_val ≤ 1 / (1 - (1 / 4 : ℝ))) ∧
       ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
       (mu_val * rho_val = pi_val ∧
         mu_val * (rho_val ^ 2) ≤ (1 / (1 - (1 / 4 : ℝ))) * pi_val))
    ∧
    (let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
     let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
     let vD := a_d ^ 2 + b_d ^ 2
     let vT := s_t ^ 2
     let cDT := a_d * s_t
     (B2.BSN_E.E_val D_rv = mD) ∧
       (B2.BSN_E.E_val T_rv = mtau) ∧
       (B2.BSN_E.E_val (fun w => D_rv w ^ 2) = mD ^ 2 + vD) ∧
       (B2.BSN_E.E_val (fun w => D_rv w * T_rv w) = mD * mtau + cDT) ∧
       (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w) =
         (mD ^ 2 + vD) * mtau + 2 * mD * cDT) ∧
       (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
         (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)) := by
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
    (by norm_num) (by norm_num) hspi hsmu0
  have h43' : (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val := gauss_pdf m_pi sig_pi a
     let mu_val := mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
     (rho_val = rho_mix_rational (1 / 4 : ℝ) L_ratio) ∧
       (0 < rho_val ∧ rho_val ≤ 1 / (1 - (1 / 4 : ℝ))) ∧
       ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
       (mu_val * rho_val = pi_val ∧
         mu_val * (rho_val ^ 2) ≤ (1 / (1 - (1 / 4 : ℝ))) * pi_val)) := by
    exact h43
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
  rcases h25 with ⟨hD, hT, hDT, hDsq, hD2T, hD2T2⟩
  exact ⟨h43', hD, hT, hDsq, hDT, hD2T, hD2T2⟩

end V0115Cert
