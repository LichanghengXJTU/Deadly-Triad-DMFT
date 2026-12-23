import DMFTFoundations

noncomputable section

namespace V0192Cert

open DMFTFoundations

theorem v0192_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (S_cnt L N M : ℕ) (p_cur : Vec) (P_mu : Mat)
    (X_traj : Omega → ℕ → Param3)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_rows : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              refine sumN_ext S_cnt _ _ ?_
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
              refine sumN_ext S_cnt _ _ ?_
              intro s hs
              rw [hP_rows s hs]
      _ = sumN S_cnt p_cur := by
              refine sumN_ext S_cnt _ _ ?_
              intro s hs
              rw [mul_one]
      _ = 1 := hp_cur
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0192Cert
