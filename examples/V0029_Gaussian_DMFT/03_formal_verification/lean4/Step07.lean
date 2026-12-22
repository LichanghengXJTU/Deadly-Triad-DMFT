import DMFTFoundations

noncomputable section

namespace V0029Cert

open DMFTFoundations

theorem v0029_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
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
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    (∀ (Sdim : ℕ) (invScale : ℝ) (Phi : Mat) (c : Vec) (s : ℕ),
      invScale * sumN N
          (fun j => Phi s j * (invScale * sumN Sdim (fun t => Phi t j * c t))) =
        sumN Sdim
          (fun t => gram_from_Phi N (invScale * invScale) Phi s t * c t)) := by
  have h := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  intro Sdim invScale Phi c s
  unfold gram_from_Phi
  have h_outer :
      sumN N (fun j => Phi s j * (invScale * sumN Sdim (fun t => Phi t j * c t))) =
        invScale * sumN N
          (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) := by
    calc
      sumN N (fun j => Phi s j * (invScale * sumN Sdim (fun t => Phi t j * c t)))
          = sumN N (fun j => invScale *
              (Phi s j * sumN Sdim (fun t => Phi t j * c t))) := by
            apply sumN_ext
            intro j hj
            ring
      _ = invScale * sumN N
            (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) := by
            exact sumN_scale_l N invScale _
  have h_inner_pull :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) =
        sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t))) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).symm
  have h_commute :
      sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t))) =
        sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) :=
    sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * c t))
  have h_factor :
      sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) =
        sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
    apply sumN_ext
    intro t ht
    calc
      sumN N (fun j => Phi s j * (Phi t j * c t))
          = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
            apply sumN_ext
            intro j hj
            ring
      _ = sumN N (fun j => Phi s j * Phi t j) * c t :=
            sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)
  have h_distribute :
      (invScale * invScale) *
          sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) =
        sumN Sdim (fun t =>
          ((invScale * invScale) * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
    calc
      (invScale * invScale) *
          sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)
          = sumN Sdim (fun t => (invScale * invScale) *
              ((sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
            exact (sumN_scale_l Sdim (invScale * invScale)
              (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).symm
      _ = sumN Sdim (fun t =>
            ((invScale * invScale) * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            apply sumN_ext
            intro t ht
            ring
  calc
    invScale * sumN N
        (fun j => Phi s j * (invScale * sumN Sdim (fun t => Phi t j * c t)))
        = invScale * (invScale * sumN N
            (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))) := by
          rw [h_outer]
    _ = (invScale * invScale) * sumN N
          (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) := by
          ring
    _ = (invScale * invScale) * sumN Sdim
          (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
          rw [h_inner_pull, h_commute, h_factor]
    _ = sumN Sdim (fun t =>
          ((invScale * invScale) * sumN N (fun j => Phi s j * Phi t j)) * c t) :=
          h_distribute

end V0029Cert

end
