From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_v0173_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold gram_from_Phi.
  assert (Hinner : forall j,
    Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t))
    = inv_sN * sumN Sdim (fun t => Phi s j * (Phi t j * c t))).
  { intros j.
    replace (Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      with (inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c t))) by ring.
    rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
    reflexivity. }
  assert (Hstep1 :
    sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN N (fun j => inv_sN * sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. apply Hinner. }
  rewrite Hstep1.
  rewrite sumN_scale_l.
  rewrite (sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * c t))).
  assert (Hinner2 : forall t,
    sumN N (fun j => Phi s j * (Phi t j * c t))
    = sumN N (fun j => Phi s j * Phi t j) * c t).
  { intros t.
    rewrite <- (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
    apply sumN_ext. intros j Hj. ring. }
  assert (Hsumt :
    sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
    = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
  { apply sumN_ext. intros t Ht. apply Hinner2. }
  rewrite Hsumt.
  replace (inv_sN * (inv_sN * sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)))
    with ((inv_sN * inv_sN) * sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)) by ring.
  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
    (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0173_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cproj : Vec),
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
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cproj t)))
    = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cproj t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cproj.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
  cbv zeta in Heq16.
  cbv zeta.
  destruct Heq16 as [Htraj [Hpair HSAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HSAC.
  - intros s.
    exact (Step07_v0173_kernel_span_projection N Sdim inv_sN Phi cproj s).
Qed.
