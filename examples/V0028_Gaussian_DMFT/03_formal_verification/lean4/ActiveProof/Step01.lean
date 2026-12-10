import DMFTFoundations

noncomputable section

namespace V0028Cert

open DMFTFoundations

/-- Step 1 (V0028): zero-source MSRJD/FGF normalization, the Gaussian
importance-ratio density identity rewritten in the expanded `(tau, xi)` form,
and conservation of the Markov marginal mass under one row-stochastic kernel
step (`sumN_S_cnt (p_cur P_mu) = 1`). -/
theorem v0028_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ) (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    ((rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
     (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)) := by
  have hZ : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho : rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    have h := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h.1.trans h.2
  have hswap :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
    sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hinner : ∀ s, s < S_cnt → sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    calc sumN S_cnt (fun sp => p_cur s * P_mu s sp)
        = p_cur s * sumN S_cnt (P_mu s) := sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = p_cur s * 1 := by rw [hP s hs]
      _ = p_cur s := mul_one _
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 :=
    hswap.trans ((sumN_ext S_cnt
      (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) p_cur hinner).trans hp)
  exact ⟨hZ, ⟨hrho, hmarkov⟩⟩

end V0028Cert
