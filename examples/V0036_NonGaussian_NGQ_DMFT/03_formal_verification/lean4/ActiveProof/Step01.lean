import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (S_cnt L N M D4 : ℕ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param4)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
      (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) := by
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
              exact congrArg (fun c : ℝ => p_cur s * c) (hP s)
      _ = sumN S_cnt p_cur := by
              refine sumN_ext S_cnt _ _ ?_
              intro s hs
              ring
      _ = 1 := hp
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0036Cert
