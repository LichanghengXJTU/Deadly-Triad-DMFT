import DMFTFoundations

noncomputable section
namespace V0075Cert
open DMFTFoundations

theorem v0075_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1)
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    ((let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
      let pi_val := gauss_pdf m_pi sig_pi a
      let mu_val := mu_mix_pdf (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
      let rho_val := rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
      (rho_val = rho_mix_rational (1 / 4) L_ratio) ∧
        (0 < rho_val ∧ rho_val ≤ 1 / (1 - 1 / 4)) ∧
          ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
            (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - 1 / 4)) * pi_val)) ∧
      ((∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel (1 / 4) P_pi P_mu0 s sp) = 1) ∧
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel (1 / 4) P_pi P_mu0 s sp)) = 1)) := by
  refine ⟨?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · refine ⟨?_, ?_⟩
    · have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
          (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
          (by norm_num) (by norm_num) hspi hsmu0
      exact h43
    · exact eq44_dynamic_mixture_markov_kernel_mass_conservation
          S_cnt (1 / 4) p_cur P_pi P_mu0 hpi hmu0 hp

end V0075Cert
