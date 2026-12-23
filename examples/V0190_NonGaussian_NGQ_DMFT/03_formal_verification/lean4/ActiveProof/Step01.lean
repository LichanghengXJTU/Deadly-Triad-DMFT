import DMFTFoundations

noncomputable section

namespace V0190Cert

open DMFTFoundations

theorem v0190_ngq_step01_markov_trace_fgf
    (S_cnt L N M : ℕ)
    (p_cur : Vec) (P_mu : Mat)
    (Omega : Type*) (E : NormExpectation Omega) (X_traj : Omega → ℕ → Param3)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
      FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hscale :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
    have hrow :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp))
          = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      rw [hP s hs]
      ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := hscale
      _ = sumN S_cnt p_cur := hrow
      _ = 1 := hp
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0190Cert
