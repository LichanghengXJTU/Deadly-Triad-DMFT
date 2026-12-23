import DMFTFoundations

noncomputable section

namespace V0238Cert

open DMFTFoundations

theorem v0238_ngq_step01_markov_trace_fgf
    (S_cnt L N M D4 : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (hp_mass : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    {Omega : Type*} (E : NormExpectation Omega)
    (X_traj : Omega → ℕ → Param4) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            rw [sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)]
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
            apply sumN_ext
            intro s hs
            exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
            apply sumN_ext
            intro s hs
            rw [hP_row s hs]
            exact mul_one (p_cur s)
      _ = 1 := hp_mass
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj

end V0238Cert
