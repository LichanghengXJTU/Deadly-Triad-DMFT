import DMFTFoundations

noncomputable section

namespace V0085Cert

open DMFTFoundations

theorem v0085_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cvec : Vec) (inv_N inv_sqrtN : ℝ)
    (h_inv_N : inv_N = inv_sqrtN * inv_sqrtN) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
      S_collective_pair B_r OP0 L0 = 0 ∧
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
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
    (∀ s, s < Sdim →
      inv_sqrtN *
          sumN N (fun j => Phi s j * (inv_sqrtN * sumN Sdim (fun t => Phi t j * cvec t))) =
        sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * cvec t)) := by
  dsimp only
  constructor
  · exact eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  · intro s hs
    unfold gram_from_Phi
    calc
      inv_sqrtN * sumN N (fun j => Phi s j * (inv_sqrtN * sumN Sdim (fun t => Phi t j * cvec t)))
          = inv_sqrtN * sumN N (fun j => inv_sqrtN * (Phi s j * sumN Sdim (fun t => Phi t j * cvec t))) := by
            have hsum1 :
                sumN N (fun j => Phi s j * (inv_sqrtN * sumN Sdim (fun t => Phi t j * cvec t))) =
                sumN N (fun j => inv_sqrtN * (Phi s j * sumN Sdim (fun t => Phi t j * cvec t))) := by
              apply sumN_ext N
              intro j hj
              ring
            rw [hsum1]
      _ = inv_sqrtN * (inv_sqrtN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t))) := by
            rw [sumN_scale_l]
      _ = (inv_sqrtN * inv_sqrtN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) := by
            ring
      _ = inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) := by
            rw [← h_inv_N]
      _ = inv_N * sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cvec t))) := by
            have hsum2 :
                sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) =
                sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cvec t))) := by
              apply sumN_ext N
              intro j hj
              exact (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * cvec t)).symm
            rw [hsum2]
      _ = inv_N * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cvec t))) := by
            rw [sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * cvec t))]
      _ = inv_N * sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cvec t) := by
            have hsum3 :
                sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cvec t))) =
                sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cvec t) := by
              apply sumN_ext Sdim
              intro t ht
              calc
                sumN N (fun j => Phi s j * (Phi t j * cvec t))
                    = sumN N (fun j => (Phi s j * Phi t j) * cvec t) := by
                      apply sumN_ext N
                      intro j hj
                      ring
                _ = (sumN N (fun j => Phi s j * Phi t j)) * cvec t :=
                      sumN_scale_r N (cvec t) (fun j => Phi s j * Phi t j)
            rw [hsum3]
      _ = sumN Sdim (fun t => inv_N * ((sumN N (fun j => Phi s j * Phi t j)) * cvec t)) := by
            exact (sumN_scale_l Sdim inv_N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cvec t)).symm
      _ = sumN Sdim (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * cvec t) := by
            apply sumN_ext Sdim
            intro t ht
            ring

end V0085Cert

end
