import DMFTFoundations

noncomputable section

namespace V0166Cert

open DMFTFoundations

theorem v0166_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : Vec) (P_mu : Mat)
    (h_mass : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (X_traj : Omega → ℕ → Param3) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  constructor
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
      (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
    have hscale : ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      have h_factor :
          sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (fun sp => P_mu s sp) :=
        sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      rw [h_factor, h_row s hs, mul_one]
    have hrow_sum :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      exact hscale s hs
    rw [hswap, hrow_sum, h_mass]
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0166Cert
