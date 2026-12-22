import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step01_markov_trace_fgf
    (S_cnt L N M : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    {Omega : Type*} (E : NormExpectation Omega)
    (X_traj : Omega → ℕ → Param3) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  constructor
  · have hmass :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
      rw [sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)]
      calc
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => p_cur s) := by
                apply sumN_ext
                intro s hs
                calc
                  sumN S_cnt (fun sp => p_cur s * P_mu s sp)
                      = p_cur s * sumN S_cnt (fun sp => P_mu s sp) :=
                          sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
                  _ = p_cur s * (1 : ℝ) :=
                          congrArg (fun x => p_cur s * x) (hP s hs)
                  _ = p_cur s := mul_one (p_cur s)
        _ = 1 := hp
    exact hmass
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0032Cert

end
