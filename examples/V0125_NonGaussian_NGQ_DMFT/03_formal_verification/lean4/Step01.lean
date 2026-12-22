import DMFTFoundations

noncomputable section

namespace V0125Cert

open DMFTFoundations

theorem v0125_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (eps : ℝ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1) :
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    ((∀ s, s < S_cnt →
        sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
      sumN S_cnt
        (fun sp => sumN S_cnt
          (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1 ∧
      (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
       let pi_val  := gauss_pdf m_pi sig_pi a
       let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
       let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
       (rho_val = rho_mix_rational eps L_ratio) ∧
       (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
       ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
       (mu_val * rho_val = pi_val ∧
        mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val))) := by
  have hFGF : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hKernel :
      (∀ s, s < S_cnt →
        sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
      sumN S_cnt
        (fun sp => sumN S_cnt
          (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1 :=
    eq44_dynamic_mixture_markov_kernel_mass_conservation
      S_cnt eps p_cur P_pi P_mu0 hpi hmu0 hp
  have hMixture :
      let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
      let pi_val  := gauss_pdf m_pi sig_pi a
      let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
      let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
      (rho_val = rho_mix_rational eps L_ratio) ∧
      (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
      ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
      (mu_val * rho_val = pi_val ∧
       mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) :=
    eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  exact ⟨hFGF, ⟨hKernel.1, hKernel.2, hMixture⟩⟩

end V0125Cert
