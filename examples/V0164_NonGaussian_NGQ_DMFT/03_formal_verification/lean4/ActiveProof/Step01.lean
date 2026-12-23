import DMFTFoundations

noncomputable section

namespace V0164Cert

open DMFTFoundations

theorem v0164_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega) (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l]
              rw [hP s hs]
              rw [mul_one]
      _ = 1 := hp
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0164Cert
