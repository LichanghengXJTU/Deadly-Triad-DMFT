import DMFTFoundations

noncomputable section

namespace V0235Cert

open DMFTFoundations

def Step07_projected_vector (N S : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => alpha * sumN S (fun t => Phi t j * c t)

theorem v0235_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (S : ℕ) (alpha inv_N : ℝ) (Phi : Mat) (proj_c : Vec) (s : ℕ)
    (halpha : alpha ^ 2 = inv_N) :
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w +
              LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
              LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi +
              LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
              LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu +
              LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
      (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w +
                 kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                 kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu +
                 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                 2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu +
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    alpha * sumN N (fun j => Phi s j * Step07_projected_vector N S alpha Phi proj_c j) =
      dot S (fun t => gram_from_Phi N inv_N Phi s t) proj_c := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h16.2.1
  · exact h16.1
  · exact h16.2.2
  · unfold dot gram_from_Phi Step07_projected_vector
    dsimp only
    have h1 :
        sumN N (fun j => Phi s j * (alpha * sumN S (fun t => Phi t j * proj_c t)))
        = sumN N (fun j => alpha * (Phi s j * sumN S (fun t => Phi t j * proj_c t))) := by
      apply sumN_ext
      intro j hj
      ring
    rw [h1]
    rw [sumN_scale_l]
    have hInner : ∀ j : ℕ,
        Phi s j * sumN S (fun t => Phi t j * proj_c t)
        = sumN S (fun t => Phi s j * (Phi t j * proj_c t)) := by
      intro j
      rw [← sumN_scale_l]
    have h2 :
        sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * proj_c t))
        = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * proj_c t))) := by
      apply sumN_ext
      intro j hj
      exact hInner j
    rw [h2]
    rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * proj_c t))]
    have hInner2 : ∀ t : ℕ,
        sumN N (fun j => Phi s j * (Phi t j * proj_c t))
        = sumN N (fun j => Phi s j * Phi t j) * proj_c t := by
      intro t
      rw [← sumN_scale_r]
      apply sumN_ext
      intro j hj
      ring
    have h3 :
        sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * proj_c t)))
        = sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * proj_c t) := by
      apply sumN_ext
      intro t ht
      exact hInner2 t
    rw [h3]
    have hα : alpha * alpha = inv_N := by
      calc
        alpha * alpha = alpha ^ 2 := by ring
        _ = inv_N := halpha
    rw [← mul_assoc, hα]
    rw [← sumN_scale_l]
    apply sumN_ext
    intro t ht
    ring

end V0235Cert
