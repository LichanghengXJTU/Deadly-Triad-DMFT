import DMFTFoundations

noncomputable section

namespace V0207Cert

open DMFTFoundations

theorem v0207_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu inv_N inv_sqrtN : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_vec w_vec : Vec)
    (hscale : inv_N = inv_sqrtN * inv_sqrtN)
    (hw : ∀ j, w_vec j = inv_sqrtN * sumN S (fun t => Phi t j * c_vec t)) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) ∧
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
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
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (∀ s : ℕ,
      inv_sqrtN * sumN N (fun j => Phi s j * w_vec j) =
        dot S (fun t => gram_from_Phi N inv_N Phi s t) c_vec) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction N M KB
    B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  refine ⟨h16.1, h16.2.1, h16.2.2, ?_⟩
  intro s
  unfold dot gram_from_Phi
  have h1 : sumN N (fun j => Phi s j * w_vec j) =
      sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_vec t))) := by
    apply sumN_ext
    intro j hj
    rw [hw j]
  have h2 : sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_vec t))) =
      inv_sqrtN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) := by
    rw [← sumN_scale_l N inv_sqrtN (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t))]
    apply sumN_ext
    intro j hj
    ring
  have h3 : sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) =
      sumN N (fun j => sumN S (fun t => (Phi s j * Phi t j) * c_vec t)) := by
    apply sumN_ext
    intro j hj
    rw [← sumN_scale_l S (Phi s j) (fun t => Phi t j * c_vec t)]
    apply sumN_ext
    intro t ht
    ring
  have h4 : sumN N (fun j => sumN S (fun t => (Phi s j * Phi t j) * c_vec t)) =
      sumN S (fun t => sumN N (fun j => (Phi s j * Phi t j) * c_vec t)) := by
    exact sumN_comm N S (fun j t => (Phi s j * Phi t j) * c_vec t)
  have h5 : sumN S (fun t => sumN N (fun j => (Phi s j * Phi t j) * c_vec t)) =
      sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
    apply sumN_ext
    intro t ht
    rw [sumN_scale_r N (c_vec t) (fun j => Phi s j * Phi t j)]
  calc
    inv_sqrtN * sumN N (fun j => Phi s j * w_vec j)
        = inv_sqrtN * sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_vec t))) := by
          rw [h1]
    _ = inv_sqrtN * (inv_sqrtN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t))) := by
          rw [h2]
    _ = inv_sqrtN * (inv_sqrtN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t)) := by
          rw [h3, h4, h5]
    _ = (inv_sqrtN * inv_sqrtN) * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
          ring
    _ = inv_N * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
          rw [← hscale]
    _ = sumN S (fun t => inv_N * ((sumN N (fun j => Phi s j * Phi t j)) * c_vec t)) := by
          rw [← sumN_scale_l S inv_N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t)]
    _ = sumN S (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
          apply sumN_ext
          intro t ht
          ring

end V0207Cert

end
