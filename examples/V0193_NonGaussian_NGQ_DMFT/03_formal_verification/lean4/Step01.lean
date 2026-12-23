import DMFTFoundations

noncomputable section

namespace V0193Cert

open DMFTFoundations

theorem v0193_ngq_step01_markov_trace_fgf
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (h_p : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, sumN S_cnt (fun sp => P_mu s sp) = 1)
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) := by
  have hinner : ∀ s, sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s
    rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
    rw [h_row s]
    ring
  have hmass : sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            rw [sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)]
      _ = sumN S_cnt (fun s => p_cur s) := by
            apply sumN_ext
            intro s hs
            exact hinner s
      _ = 1 := h_p
  have hfgf : FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ :=
    eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  exact ⟨hmass, hfgf⟩

end V0193Cert

end
