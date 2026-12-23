import DMFTFoundations

noncomputable section
namespace V0198Cert
open DMFTFoundations

theorem v0198_step07_causal_saddle_reduction
    (N M S B : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (inv_N : ℝ)
    (hK : inv_N = inv_sN * inv_sN) :
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    (∀ s, s < S →
      inv_sN * sumN N
          (fun j => Phi s j *
            (inv_sN * sumN S (fun t => Phi t j * c t)))
        = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t)) ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w + LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
                LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi + LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
                LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu + LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
        (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                   kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                   2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu + 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  rcases h16 with ⟨h_traj, h_pair, h_ac⟩
  constructor
  · exact h_pair
  constructor
  · intro s hs
    have h_inside :
        sumN N (fun j => Phi s j *
            (inv_sN * sumN S (fun t => Phi t j * c t)))
          = inv_sN * sumN N
              (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) := by
      rw [← sumN_scale_l N inv_sN
        (fun j => Phi s j * sumN S (fun t => Phi t j * c t))]
      apply sumN_ext
      intro j hj
      ring
    have h_comm :
        sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))
          = sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
      have h1 :
          sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))
            = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := by
        apply sumN_ext
        intro j hj
        rw [← sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)]
      calc
        sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))
            = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := h1
        _ = sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
              exact sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))
    have h_t :
        ∀ t, inv_N * sumN N (fun j => Phi s j * (Phi t j * c t))
            = gram_from_Phi N inv_N Phi s t * c t := by
      intro t
      have h_scale :
          sumN N (fun j => Phi s j * (Phi t j * c t))
            = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
        apply sumN_ext
        intro j hj
        ring
      rw [h_scale]
      rw [sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)]
      unfold gram_from_Phi
      ring
    calc
      inv_sN * sumN N
          (fun j => Phi s j *
            (inv_sN * sumN S (fun t => Phi t j * c t)))
          = inv_sN * (inv_sN * sumN N
              (fun j => Phi s j * sumN S (fun t => Phi t j * c t))) := by
                rw [h_inside]
      _ = (inv_sN * inv_sN) * sumN N
              (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) := by
                ring
      _ = inv_N * sumN N
              (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) := by
                rw [← hK]
      _ = inv_N * sumN S
              (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
                rw [h_comm]
      _ = sumN S
              (fun t => inv_N * sumN N (fun j => Phi s j * (Phi t j * c t))) := by
                rw [← sumN_scale_l S inv_N
                  (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))]
      _ = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t) := by
                apply sumN_ext
                intro t ht
                exact h_t t
  constructor
  · exact h_traj
  · exact h_ac

end V0198Cert
