import DMFTFoundations

noncomputable section
namespace V0165Cert
open DMFTFoundations

theorem v0165_ngq_step01_markov_trace_fgf
    (Omega : Type*) (E : NormExpectation Omega)
    (L N M B S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_pmass : sumN S_cnt p_cur = 1)
    (h_Pstoch : ∀ s, s < S_cnt → sumN S_cnt (fun s' => P_mu s s') = 1) :
    sumN S_cnt (fun s' => sumN S_cnt (fun s => p_cur s * P_mu s s')) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  have hrow : ∀ s, s < S_cnt → sumN S_cnt (fun s' => p_cur s * P_mu s s') = p_cur s := by
    intro s hs
    calc
      sumN S_cnt (fun s' => p_cur s * P_mu s s') = p_cur s * sumN S_cnt (fun s' => P_mu s s') := by
        exact sumN_scale_l S_cnt (p_cur s) (fun s' => P_mu s s')
      _ = p_cur s * 1 := by
        rw [h_Pstoch s hs]
      _ = p_cur s := by
        rw [mul_one]
  have hmass : sumN S_cnt (fun s' => sumN S_cnt (fun s => p_cur s * P_mu s s')) = 1 := by
    calc
      sumN S_cnt (fun s' => sumN S_cnt (fun s => p_cur s * P_mu s s'))
          = sumN S_cnt (fun s => sumN S_cnt (fun s' => p_cur s * P_mu s s')) := by
              exact sumN_comm S_cnt S_cnt (fun s' s => p_cur s * P_mu s s')
      _ = sumN S_cnt p_cur := by
              refine sumN_ext S_cnt (fun s => sumN S_cnt (fun s' => p_cur s * P_mu s s')) p_cur ?_
              intro s hs
              change sumN S_cnt (fun s' => p_cur s * P_mu s s') = p_cur s
              exact hrow s hs
      _ = 1 := h_pmass
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  exact ⟨hmass, hfgf⟩

end V0165Cert
