import DMFTFoundations

open DMFTFoundations

noncomputable section

namespace V0197Cert

theorem v0197_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (S_cnt L N M D4 : ℕ) (p_cur : Vec) (P_mu : Mat)
    (X_traj : Omega → ℕ → Param4)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hp : sumN S_cnt p_cur = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ := by
  constructor
  · have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hcomm]
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s) := by
      apply sumN_ext
      intro s hs
      have hscale := sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      rw [hscale]
      rw [hP_row s hs]
      ring
    rw [hinner]
    exact hp
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0197Cert

end
