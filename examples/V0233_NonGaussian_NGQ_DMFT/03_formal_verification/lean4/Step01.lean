import DMFTFoundations
noncomputable section
namespace V0233Cert
open DMFTFoundations

theorem v0233_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : ℕ → Vec)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩) := by
  have hmarg :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    rw [← sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)]
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp), hP s hs]
      ring
    rw [hinner]
    exact hp
  have hfgf :
      FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  exact ⟨hmarg, hfgf⟩

end V0233Cert
end
