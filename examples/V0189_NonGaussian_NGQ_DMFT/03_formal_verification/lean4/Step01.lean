import DMFTFoundations

noncomputable section

namespace V0189Cert

open DMFTFoundations

theorem v0189_ngq_step01_markov_trace_fgf
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : Mat)
    (X_traj : Omega → ℕ → Param3)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  constructor
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hswap]
    have hinner : ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
      rw [hP s hs]
      ring
    have hsum :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s) := by
      apply sumN_ext
      intro s hs
      exact hinner s hs
    rw [hsum, hp]
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0189Cert
