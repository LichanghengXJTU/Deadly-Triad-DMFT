import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step01_markov_trace_fgf
    (S_cnt L N M : ℕ)
    (p_cur : Vec)
    (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    {Omega : Type*}
    (E : NormExpectation Omega)
    (X_traj : Omega → ℕ → Param3) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩) := by
  constructor
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hswap]
    have hrow : ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (fun sp => P_mu s sp) := by
                exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
        _ = p_cur s := by
                rw [hP s hs]
                ring
    have hcollapse :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      exact hrow s hs
    rw [hcollapse]
    exact hp
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0034Cert
