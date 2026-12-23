import DMFTFoundations

noncomputable section

namespace V0253Cert

open DMFTFoundations

theorem v0253_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ) (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  have hcomm :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hinner : ∀ s, s < S_cnt →
      sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    calc
      sumN S_cnt (fun sp => p_cur s * P_mu s sp)
          = p_cur s * sumN S_cnt (fun sp => P_mu s sp) := by
            exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = p_cur s * 1 := by
            rw [hP s hs]
      _ = p_cur s := by
            exact mul_one (p_cur s)
  have houter :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur := by
    exact sumN_ext S_cnt
      (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
      p_cur hinner
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt p_cur := houter
      _ = 1 := hp
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  exact ⟨hmass, hfgf⟩

end V0253Cert
