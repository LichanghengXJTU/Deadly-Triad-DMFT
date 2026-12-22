import DMFTFoundations

noncomputable section

namespace V0117Cert

open DMFTFoundations

theorem v0117_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (eps m_pi m_mu0 sig_pi sig_mu0 a mD mtau s_t a_d b_d : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hepsq : eps = 1 / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0);
     let pi_val := gauss_pdf m_pi sig_pi a;
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a;
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a;
     (rho_val = rho_mix_rational eps L_ratio) ∧
     (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (mu_val * rho_val = pi_val ∧
       mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val))
    ∧
    ((1 : ℝ) / (1 - eps) = 4 / 3)
    ∧
    (let E := B2.BSN_E;
     let Z1 := B2.BSN_Z1;
     let Z2 := B2.BSN_Z2;
     let tau := fun w => mtau + s_t * Z1 w;
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w;
     let v_tau := s_t ^ 2;
     let c_Dt := a_d * s_t;
     let v_D := a_d ^ 2 + b_d ^ 2;
     E.E_val Delta = mD ∧
       E.E_val tau = mtau ∧
       (E.E_val (fun w => Delta w * tau w)) = mD * mtau + c_Dt ∧
       (E.E_val (fun w => Delta w ^ 2)) = mD ^ 2 + v_D ∧
       (E.E_val (fun w => Delta w ^ 2 * tau w)) =
          (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt ∧
       (E.E_val (fun w => Delta w ^ 2 * tau w ^ 2)) =
          (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)
    := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  · rw [hepsq]
    norm_num
  · exact eq25_wick_2d_gaussian_moments_1_to_4
      B2 mD mtau s_t a_d b_d

end V0117Cert
