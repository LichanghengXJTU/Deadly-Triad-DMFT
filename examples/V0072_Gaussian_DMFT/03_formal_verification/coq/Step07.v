From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w_from_c (N : nat) (inv_sN : R) (Phi : Mat) (c_w : Vec) : Vec :=
  fun j => inv_sN * sumN N (fun s => Phi s j * c_w s).

Definition step07_Vw_from_w (N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * w j).

Theorem v0072_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : nat) (Phi : Mat) (c_w_vec : Vec),
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
    - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  S_collective_pair B_r OP0 L0 = 0 /\
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
    - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
           + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
           + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
           + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
           + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
           + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
    - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
               + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
               + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
               + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
               + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
               + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
  (forall s : nat,
    step07_Vw_from_w Sdim inv_sN Phi
      (step07_w_from_c Sdim inv_sN Phi c_w_vec) s =
    dot Sdim
      (fun t => gram_from_Phi Sdim (inv_sN * inv_sN) Phi s t)
      c_w_vec).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Sdim Phi c_w_vec.
  cbv zeta.
  assert (Heq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  cbv zeta in Heq.
  destruct Heq as [Htraj [Hpair HAC]].
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s.
    unfold step07_Vw_from_w, step07_w_from_c, dot, gram_from_Phi.
    assert (Hstep1 :
      sumN Sdim
        (fun j => Phi s j *
          (inv_sN * sumN Sdim (fun t => Phi t j * c_w_vec t)))
      =
      sumN Sdim
        (fun j => inv_sN *
          (Phi s j * sumN Sdim (fun t => Phi t j * c_w_vec t)))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hstep1.
    rewrite sumN_scale_l.
    transitivity
      ((inv_sN * inv_sN) *
        sumN Sdim
          (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_vec t))).
    { ring. }
    assert (Hinner :
      sumN Sdim (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_vec t))
      =
      sumN Sdim
        (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c_w_vec t)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite Hinner.
    rewrite (sumN_comm Sdim Sdim
      (fun j t => Phi s j * (Phi t j * c_w_vec t))).
    rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
      (fun t => sumN Sdim (fun j => Phi s j * (Phi t j * c_w_vec t)))).
    apply sumN_ext.
    intros t Ht.
    assert (Hpull :
      sumN Sdim (fun j => Phi s j * (Phi t j * c_w_vec t))
      =
      sumN Sdim (fun j => Phi s j * Phi t j) * c_w_vec t).
    { rewrite <- (sumN_scale_r Sdim (c_w_vec t)
        (fun j => Phi s j * Phi t j)).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hpull.
    ring.
Qed.
