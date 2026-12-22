import DMFTFoundations

noncomputable section

namespace V0057Cert

open DMFTFoundations

theorem v0057_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega) (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
            apply sumN_ext
            intro i hi
            exact sumN_scale_l S_cnt (p_cur i) (fun sp => P_mu i sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
            apply sumN_ext
            intro i hi
            rw [hP i hi]
      _ = sumN S_cnt p_cur := by
            apply sumN_ext
            intro i hi
            exact mul_one (p_cur i)
      _ = 1 := hp
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0057Cert
