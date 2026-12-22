import DMFTFoundations

noncomputable section

namespace V0065Cert

open DMFTFoundations

theorem v0065_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_mass : sumN S_cnt p_cur = 1)
    (h_stoch : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              rw [h_stoch s hs]
              rw [mul_one]
      _ = 1 := h_mass
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0065Cert

end
