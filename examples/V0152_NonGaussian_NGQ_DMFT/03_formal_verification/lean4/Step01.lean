import DMFTFoundations

noncomputable section

namespace V0152Cert

open DMFTFoundations

theorem v0152_ngq_step01_markov_trace_fgf
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
              apply sumN_ext
              intro s hs
              exact congrArg (fun x => p_cur s * x) (hrow s hs)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              exact mul_one (p_cur s)
      _ = 1 := hp_sum
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0152Cert
