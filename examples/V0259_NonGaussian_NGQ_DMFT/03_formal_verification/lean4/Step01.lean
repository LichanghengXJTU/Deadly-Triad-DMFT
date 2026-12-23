import DMFTFoundations

noncomputable section

namespace V0259Cert

open DMFTFoundations

theorem v0259_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ) (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hp_sum : sumN S_cnt p_cur = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext S_cnt
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext S_cnt
              intro s hs
              rw [hP_row s hs]
              exact mul_one (p_cur s)
      _ = 1 := hp_sum
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0259Cert

end
