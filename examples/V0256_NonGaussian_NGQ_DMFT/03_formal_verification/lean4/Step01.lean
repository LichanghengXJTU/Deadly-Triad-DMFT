import DMFTFoundations

noncomputable section

namespace V0256Cert

open DMFTFoundations

theorem v0256_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param3)
    (h_mass : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
            refine sumN_ext S_cnt
              (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
              (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) ?_
            intro s _
            exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
            refine sumN_ext S_cnt
              (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp))
              (fun s => p_cur s * 1) ?_
            intro s hs
            change p_cur s * sumN S_cnt (fun sp => P_mu s sp) = p_cur s * 1
            rw [h_row s hs]
      _ = sumN S_cnt p_cur := by
            refine sumN_ext S_cnt
              (fun s => p_cur s * 1)
              (fun s => p_cur s) ?_
            intro s _
            exact mul_one (p_cur s)
      _ = 1 := h_mass
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0256Cert
