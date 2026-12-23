import DMFTFoundations

noncomputable section

namespace V0243Cert

open DMFTFoundations

theorem v0243_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega) (L N M S_cnt : ℕ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param3)
    (h_prob : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · have h_step :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      have hscale :
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) =
            p_cur s * sumN S_cnt (fun sp => P_mu s sp) := by
        exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      rw [hscale, h_row s hs]
      ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt p_cur := h_step
      _ = 1 := h_prob
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0243Cert

end
