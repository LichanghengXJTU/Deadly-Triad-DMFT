import DMFTFoundations

noncomputable section

namespace V0248Cert

open DMFTFoundations

theorem v0248_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (h_p : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
              apply sumN_ext
              intro s hs
              rw [h_row s hs]
      _ = sumN S_cnt p_cur * 1 := by
              exact sumN_scale_r S_cnt (1 : ℝ) p_cur
      _ = 1 := by
              rw [h_p]
              ring
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0248Cert
