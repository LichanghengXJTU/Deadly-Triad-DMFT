import DMFTFoundations

noncomputable section

namespace V0073Cert

open DMFTFoundations

theorem v0073_step09_tilted_gaussian_and_wick_moments
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ) :
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val := gauss_pdf m_pi sig_pi a
     let mu_val := mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
     (rho_val = rho_mix_rational (1 / 4 : ℝ) L_ratio) ∧
     (0 < rho_val ∧ rho_val ≤ 1 / (1 - (1 / 4 : ℝ))) ∧
     ((1 : ℝ) / (1 - (1 / 4 : ℝ)) = 4 / 3) ∧
     (mu_val * rho_val = pi_val ∧
      mu_val * (rho_val ^ 2) ≤ (1 / (1 - (1 / 4 : ℝ))) * pi_val))
    ∧
    (let E := B2.BSN_E
     let Z1 := B2.BSN_Z1
     let Z2 := B2.BSN_Z2
     let tau := fun w => mtau + s_t * Z1 w
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w
     let v_tau := s_t ^ 2
     let c_Dt := a_d * s_t
     let v_D := a_d ^ 2 + b_d ^ 2
     (E.E_val (fun w => Delta w ^ 2 * tau w ^ 2) =
        (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
          4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) := by
  have h43 :
      (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
       let pi_val := gauss_pdf m_pi sig_pi a
       let mu_val := mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
       let rho_val := rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
       (rho_val = rho_mix_rational (1 / 4 : ℝ) L_ratio) ∧
       (0 < rho_val ∧ rho_val ≤ 1 / (1 - (1 / 4 : ℝ))) ∧
       ((1 : ℝ) / (1 - (1 / 4 : ℝ)) = 4 / 3) ∧
       (mu_val * rho_val = pi_val ∧
        mu_val * (rho_val ^ 2) ≤ (1 / (1 - (1 / 4 : ℝ))) * pi_val)) :=
    eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
      (by norm_num) (by norm_num) hspi hsmu0
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
  rcases h25 with ⟨_, _, _, _, _, hWick⟩
  exact ⟨h43, hWick⟩

end V0073Cert
