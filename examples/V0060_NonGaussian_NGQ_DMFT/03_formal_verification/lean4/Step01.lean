import DMFTFoundations

noncomputable section

namespace V0060Cert

open DMFTFoundations

theorem v0060_ngq_step01_markov_trace_fgf
    (S_cnt L N M : ℕ)
    (p_cur : Vec)
    (P_mu : Mat)
    (Omega : Type*)
    (E : NormExpectation Omega)
    (X_traj : Omega → ℕ → Param3)
    (hprob : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ComplexVal.mk 1 0) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              change sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s * sumN S_cnt (fun sp => P_mu s sp)
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              change p_cur s * sumN S_cnt (fun sp => P_mu s sp) = p_cur s
              rw [hP s hs, mul_one]
      _ = 1 := hprob
  · simpa using eq05_fgf_zero_source_normalization E L N M X_traj

end V0060Cert
