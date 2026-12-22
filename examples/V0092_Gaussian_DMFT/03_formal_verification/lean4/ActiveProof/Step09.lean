import DMFTFoundations

noncomputable section

namespace V0092Cert

open DMFTFoundations

theorem v0092_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hepsQuarter : eps = 1 / 4)
    (mD mtau s_t a_d b_d : ℝ) :
    let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
    let pi_val := gauss_pdf m_pi sig_pi a
    let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
    let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
    let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
    let vD := a_d ^ 2 + b_d ^ 2
    let vT := s_t ^ 2
    let cDT := a_d * s_t
    (rho_val = rho_mix_rational eps L_ratio) ∧
    (0 < rho_val ∧ rho_val ≤ 4 / 3) ∧
    ((1 : ℝ) / (1 - eps) = 4 / 3) ∧
    (mu_val * rho_val = pi_val ∧
      mu_val * (rho_val ^ 2) ≤ (4 / 3) * pi_val) ∧
    (B2.BSN_E.E_val D_rv = mD) ∧
    (B2.BSN_E.E_val T_rv = mtau) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2) = mD ^ 2 + vD) ∧
    (B2.BSN_E.E_val (fun w => D_rv w * T_rv w) = mD * mtau + cDT) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w) =
      (mD ^ 2 + vD) * mtau + 2 * mD * cDT) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
      (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2) := by
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4
    B2 mD mtau s_t a_d b_d
  dsimp only at h43 h25 ⊢
  have hepsInv : (1 : ℝ) / (1 - eps) = 4 / 3 := by
    rw [hepsQuarter]
    norm_num
  have hBound : 0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ∧
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ≤ 4 / 3 := by
    refine ⟨h43.2.1.1, ?_⟩
    simpa [hepsInv] using h43.2.1.2
  have hSecond :
      mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
          rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
        gauss_pdf m_pi sig_pi a ∧
      mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
          (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) ≤
        (4 / 3) * gauss_pdf m_pi sig_pi a := by
    refine ⟨h43.2.2.2.1, ?_⟩
    simpa [hepsInv] using h43.2.2.2.2
  have hWickBlock :
      (B2.BSN_E.E_val (fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) = mD) ∧
      (B2.BSN_E.E_val (fun w => mtau + s_t * B2.BSN_Z1 w) = mtau) ∧
      (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2) =
          mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) ∧
      (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) * (mtau + s_t * B2.BSN_Z1 w)) =
          mD * mtau + a_d * s_t) ∧
      (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w)) =
          (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t)) ∧
      (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
          (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
            4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) := by
    exact ⟨h25.1, h25.2.1, h25.2.2.2.1, h25.2.2.1, h25.2.2.2.2.1, h25.2.2.2.2.2⟩
  refine ⟨h43.1, ?_⟩
  refine ⟨hBound, ?_⟩
  refine ⟨hepsInv, ?_⟩
  refine ⟨hSecond, ?_⟩
  exact hWickBlock

end V0092Cert
