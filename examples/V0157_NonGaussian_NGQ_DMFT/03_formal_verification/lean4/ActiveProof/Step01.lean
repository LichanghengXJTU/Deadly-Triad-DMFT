import DMFTFoundations

noncomputable section

namespace V0157Cert

open DMFTFoundations

theorem v0157_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (S_cnt L N M : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param3)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hp_sum : sumN S_cnt p_cur = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  have hswap :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hrow :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => p_cur s * 1) := by
    apply sumN_ext
    intro s hs
    rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
    rw [hP_row s hs]
  have hunit :
      sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
    apply sumN_ext
    intro s hs
    ring
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt (fun s => p_cur s * 1) := hrow
      _ = sumN S_cnt p_cur := hunit
      _ = 1 := hp_sum
  constructor
  · exact hmarkov
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0157Cert
