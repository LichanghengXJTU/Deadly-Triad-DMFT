From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection_identity :
  forall (Nphi Sdim : nat) (inv_Nphi : R) (Phi : Mat) (cvec : Vec) (s : nat),
    sumN Sdim
      (fun t => gram_from_Phi Nphi (inv_Nphi * inv_Nphi) Phi s t * cvec t)
    = inv_Nphi *
      sumN Nphi
        (fun j => Phi s j *
          (inv_Nphi * sumN Sdim (fun t => Phi t j * cvec t))).
Proof.
  intros Nphi Sdim inv_Nphi Phi cvec s.
  unfold gram_from_Phi.
  transitivity
    (sumN Sdim
      (fun t => (inv_Nphi * inv_Nphi) *
        (sumN Nphi (fun j => Phi s j * Phi t j) * cvec t))).
  - apply sumN_ext.
    intros t Ht.
    ring.
  - rewrite sumN_scale_l.
    assert (Hinner :
      forall t,
        sumN Nphi (fun j => Phi s j * Phi t j) * cvec t =
        sumN Nphi (fun j => (Phi s j * Phi t j) * cvec t)).
    { intros t. symmetry. apply sumN_scale_r. }
    rewrite (sumN_ext Sdim
      (fun t => sumN Nphi (fun j => Phi s j * Phi t j) * cvec t)
      (fun t => sumN Nphi (fun j => (Phi s j * Phi t j) * cvec t))
      (fun t Ht => Hinner t)).
    rewrite sumN_comm.
    assert (Hfac :
      forall j,
        sumN Sdim (fun t => (Phi s j * Phi t j) * cvec t) =
        Phi s j * sumN Sdim (fun t => Phi t j * cvec t)).
    { intros j.
      transitivity
        (sumN Sdim (fun t => Phi s j * (Phi t j * cvec t))).
      - apply sumN_ext.
        intros t Ht.
        ring.
      - apply sumN_scale_l. }
    rewrite (sumN_ext Nphi
      (fun j => sumN Sdim (fun t => (Phi s j * Phi t j) * cvec t))
      (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t))
      (fun j Hj => Hfac j)).
    assert (Hright :
      sumN Nphi
        (fun j => Phi s j *
          (inv_Nphi * sumN Sdim (fun t => Phi t j * cvec t))) =
      inv_Nphi *
        sumN Nphi
          (fun j => Phi s j *
            sumN Sdim (fun t => Phi t j * cvec t))).
    { transitivity
        (sumN Nphi
          (fun j => inv_Nphi *
            (Phi s j * sumN Sdim (fun t => Phi t j * cvec t)))).
      - apply sumN_ext.
        intros j Hj.
        ring.
      - apply sumN_scale_l. }
    rewrite Hright.
    ring.
Qed.

Theorem v0046_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Nphi Sdim : nat) (inv_Nphi : R) (Phi : Mat) (cvec : Vec) (s : nat),
    (let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
     let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
     S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
       - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt) /\
     S_collective_pair B_r OP0 L0 = 0 /\
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
                LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
                LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
                LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
                LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
                LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)) -
       (1 / 2) * (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
                  kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
                  kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
                  2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
                  2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
                  2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (sumN Sdim
       (fun t => gram_from_Phi Nphi (inv_Nphi * inv_Nphi) Phi s t * cvec t)
     = inv_Nphi *
       sumN Nphi
         (fun j => Phi s j *
           (inv_Nphi * sumN Sdim (fun t => Phi t j * cvec t)))).
Proof.
  intros.
  split.
  - exact (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  - apply step07_kernel_projection_identity.
Qed.
