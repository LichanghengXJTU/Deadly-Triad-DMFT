import DMFTFoundations

noncomputable section

namespace V0001Cert

open DMFTFoundations

private def step07_phiT_c (S N : ℕ) (a : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => a * sumN S (fun t => Phi t j * c t)

private def step07_phi_w (N : ℕ) (a : ℝ) (Phi : Mat) (w : Vec) : Vec :=
  fun s => a * sumN N (fun j => Phi s j * w j)

theorem v0001_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_vec : Vec) (inv_N inv_sqrtN : ℝ)
    (h_inv : inv_sqrtN * inv_sqrtN = inv_N) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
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
                  2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (step07_phi_w N inv_sqrtN Phi (step07_phiT_c S N inv_sqrtN Phi c_vec) =
      fun s => sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_vec t)) := by
  constructor
  · have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
    dsimp only at h16
    exact h16
  · funext s
    dsimp only [step07_phi_w, step07_phiT_c, gram_from_Phi]
    have h_pull_a :
        sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_vec t)))
          = sumN N (fun j => inv_sqrtN * (Phi s j * sumN S (fun t => Phi t j * c_vec t))) := by
      apply sumN_ext
      intro j _
      ring
    have h_inner_scale : ∀ j,
        Phi s j * sumN S (fun t => Phi t j * c_vec t)
          = sumN S (fun t => Phi s j * (Phi t j * c_vec t)) := by
      intro j
      rw [sumN_scale_l]
    have h_sum_pull :
        sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t))
          = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c_vec t))) := by
      apply sumN_ext
      intro j _
      exact h_inner_scale j
    have h_c_factor : ∀ t,
        sumN N (fun j => Phi s j * (Phi t j * c_vec t))
          = sumN N (fun j => (Phi s j * Phi t j) * c_vec t) := by
      intro t
      apply sumN_ext
      intro j _
      ring
    have h_inner_c : ∀ t,
        sumN N (fun j => Phi s j * (Phi t j * c_vec t))
          = sumN N (fun j => Phi s j * Phi t j) * c_vec t := by
      intro t
      rw [h_c_factor t, sumN_scale_r]
    have h_outer_c :
        sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c_vec t)))
          = sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * c_vec t) := by
      apply sumN_ext
      intro t _
      exact h_inner_c t
    have h_scale_outer :
        inv_N * sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * c_vec t)
          = sumN S (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
      rw [← sumN_scale_l]
      apply sumN_ext
      intro t _
      ring
    calc
      inv_sqrtN * sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_vec t)))
          = inv_sqrtN * sumN N
              (fun j => inv_sqrtN * (Phi s j * sumN S (fun t => Phi t j * c_vec t))) := by
              rw [h_pull_a]
      _ = inv_sqrtN * (inv_sqrtN *
              sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t))) := by
              rw [sumN_scale_l]
      _ = (inv_sqrtN * inv_sqrtN) *
              sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) := by
              ring
      _ = inv_N * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) := by
              rw [h_inv]
      _ = inv_N * sumN S
              (fun t => sumN N (fun j => Phi s j * (Phi t j * c_vec t))) := by
              rw [h_sum_pull]
              rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c_vec t))]
      _ = inv_N * sumN S
              (fun t => sumN N (fun j => Phi s j * Phi t j) * c_vec t) := by
              rw [h_outer_c]
      _ = sumN S (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
              exact h_scale_outer

end V0001Cert
