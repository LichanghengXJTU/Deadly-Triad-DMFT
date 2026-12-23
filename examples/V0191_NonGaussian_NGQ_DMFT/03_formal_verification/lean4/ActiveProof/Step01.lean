import DMFTFoundations

noncomputable section

namespace V0191Cert

open DMFTFoundations

theorem v0191_ngq_step01_markov_trace_fgf {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (X_traj : Omega → ℕ → Param3)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  have hcons :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
            apply sumN_ext
            intro s _
            calc
              sumN S_cnt (fun sp => p_cur s * P_mu s sp)
                  = p_cur s * sumN S_cnt (fun sp => P_mu s sp) := by
                    exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
              _ = p_cur s * 1 := by rw [hP s]
              _ = p_cur s := by rw [mul_one]
      _ = 1 := hp
  constructor
  · exact hcons
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0191Cert
