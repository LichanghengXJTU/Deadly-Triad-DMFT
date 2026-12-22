import DMFTFoundations

noncomputable section

namespace V0044Cert

open DMFTFoundations

theorem v0044_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (inv_N : ℝ) (Phi : Mat) (c : Vec) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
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
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    (∀ s : ℕ,
      sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t) =
        sumN N (fun j => Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c t)))) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  rcases h16 with ⟨h_traj, h_pair, h_ac⟩
  refine ⟨h_traj, h_pair, h_ac, ?_⟩
  intro s
  have h1 :
      sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t) =
        sumN Sdim (fun t => inv_N * sumN N (fun j => (Phi s j * Phi t j) * c t)) := by
    apply sumN_ext
    intro t ht
    unfold gram_from_Phi
    calc
      (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c t
          = inv_N * (sumN N (fun j => Phi s j * Phi t j) * c t) := by ring
      _ = inv_N * sumN N (fun j => (Phi s j * Phi t j) * c t) := by
            rw [sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)]
  have h2 :
      sumN Sdim (fun t => inv_N * sumN N (fun j => (Phi s j * Phi t j) * c t)) =
        inv_N * sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t)) := by
    rw [sumN_scale_l Sdim inv_N (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t))]
  have h3 :
      sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t)) =
        sumN N (fun j => sumN Sdim (fun t => (Phi s j * Phi t j) * c t)) := by
    exact sumN_comm Sdim N (fun t j => (Phi s j * Phi t j) * c t)
  have h4 :
      sumN N (fun j => sumN Sdim (fun t => (Phi s j * Phi t j) * c t)) =
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) := by
    apply sumN_ext
    intro j hj
    have h_inner :
        sumN Sdim (fun t => (Phi s j * Phi t j) * c t) =
          sumN Sdim (fun t => Phi s j * (Phi t j * c t)) := by
      apply sumN_ext
      intro t ht
      ring
    rw [h_inner, sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)]
  have h5 :
      inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) =
        sumN N (fun j => Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c t))) := by
    rw [← sumN_scale_l N inv_N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))]
    apply sumN_ext
    intro j hj
    ring
  calc
    sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t)
        = sumN Sdim (fun t => inv_N * sumN N (fun j => (Phi s j * Phi t j) * c t)) := h1
    _ = inv_N * sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t)) := h2
    _ = inv_N * sumN N (fun j => sumN Sdim (fun t => (Phi s j * Phi t j) * c t)) := by rw [h3]
    _ = inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) := by rw [h4]
    _ = sumN N (fun j => Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c t))) := h5

end V0044Cert

end
