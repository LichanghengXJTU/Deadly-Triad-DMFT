import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : Vec)
    (P_mu : ℕ → ℕ → ℝ)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (X_traj : Omega → ℕ → Param3) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
      (FGF_Z E L N M X_traj zero_sources = (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal)) := by
  have hinner :
      ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
    rw [hP_row s hs]
    rw [mul_one]
  have houter :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt p_cur := by
    exact sumN_ext S_cnt
      (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
      p_cur
      (by
        intro s hs
        exact hinner s hs)
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
            sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt p_cur := houter
      _ = 1 := hp_sum
  have hfgf :
      FGF_Z E L N M X_traj zero_sources = (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal) :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  exact ⟨hmarkov, hfgf⟩

end V0020Cert
