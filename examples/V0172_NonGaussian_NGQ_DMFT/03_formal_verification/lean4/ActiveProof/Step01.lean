import DMFTFoundations

noncomputable section

namespace V0172Cert

open DMFTFoundations

theorem v0172_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ) (p_cur : Vec) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param4)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩ := by
  constructor
  · have hinner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      have hscale :
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) =
            p_cur s * sumN S_cnt (fun sp => P_mu s sp) :=
        sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      have hrow_s : sumN S_cnt (fun sp => P_mu s sp) = 1 := hrow s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (fun sp => P_mu s sp) := hscale
        _ = p_cur s * 1 := by rw [hrow_s]
        _ = p_cur s := by ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
              sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
            apply sumN_ext
            intro s hs
            exact hinner s hs
      _ = 1 := hp
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0172Cert

end
