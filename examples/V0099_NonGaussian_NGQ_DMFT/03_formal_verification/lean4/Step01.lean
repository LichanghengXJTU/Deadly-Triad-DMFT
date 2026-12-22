import DMFTFoundations

noncomputable section

namespace V0099Cert

open DMFTFoundations

theorem v0099_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ) (X_traj : Omega → ℕ → Param3)
    (eps : ℝ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1)
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    (∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1 ∧
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      rho_mix_rational eps
        (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)) ∧
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ∧
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ≤ 1 / (1 - eps)) ∧
    ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      gauss_pdf m_pi sig_pi a ∧
     mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) ≤
      (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a) := by
  have h0 : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have h44 :=
    eq44_dynamic_mixture_markov_kernel_mass_conservation
      S_cnt eps p_cur P_pi P_mu0 hpi hmu0 hp
  have h43 :=
    eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  dsimp only at h43
  rcases h43 with ⟨hρeq, hrest1⟩
  rcases hrest1 with ⟨hρb, hrest2⟩
  rcases hrest2 with ⟨hfour, hdens⟩
  refine ⟨h0, ?_⟩
  refine ⟨h44.1, ?_⟩
  refine ⟨h44.2, ?_⟩
  refine ⟨hρeq, ?_⟩
  refine ⟨hρb, ?_⟩
  refine ⟨hfour, ?_⟩
  exact hdens

end V0099Cert
