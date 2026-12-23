import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

theorem v0263_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_p_sum : sumN S_cnt p_cur = 1)
    (h_P_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              rw [sumN_comm]
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l, h_P_row s hs]
              ring
      _ = 1 := h_p_sum
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0263Cert

end
