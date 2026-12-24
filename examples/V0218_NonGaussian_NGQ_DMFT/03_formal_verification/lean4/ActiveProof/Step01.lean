import DMFTFoundations

noncomputable section

namespace V0218Cert

open DMFTFoundations

def step01_rho (sig_pi sig_mu R tau : ℝ) : ℝ :=
  (sig_mu / sig_pi) *
    Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2))

theorem Step01_prior
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec)
    (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu R tau : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    : FGF_Z E L N M X_traj zero_sources = (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal)
      ∧ sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1
      ∧ step01_rho sig_pi sig_mu R tau
          = (sig_mu / sig_pi) *
              Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
              Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
    have hinner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (fun sp => P_mu s sp) :=
                sumN_scale_l S_cnt (p_cur s) (P_mu s)
        _ = p_cur s * 1 := by rw [hP_row s hs]
        _ = p_cur s := mul_one (p_cur s)
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt p_cur :=
            sumN_ext S_cnt
              (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
              p_cur hinner
      _ = 1 := hp_cur
  · unfold step01_rho
    rw [Real.exp_add]
    ring

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0218_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec)
    (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu R tau : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      FGF_Z E L N M X_traj zero_sources = (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal)
      ∧ sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1
      ∧ step01_rho sig_pi sig_mu R tau
          = (sig_mu / sig_pi) *
              Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
              Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0218Cert
