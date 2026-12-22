From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_OP
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R) : CollectiveOP :=
  zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm.

Definition step07_L0
  (LUwd LUwt LUpd LUpt LUmd LUmt : R) : ConjugateOP :=
  zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt.

Definition step07_embed (Sfeat N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN Sfeat (fun t => Phi t j * c t).

Definition step07_project (N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * w j).

Definition step07_Kmul (Sfeat N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN Sfeat (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Lemma step07_kernel_projection_pointwise :
  forall (Sfeat N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_project N inv_sN Phi
      (step07_embed Sfeat N inv_sN Phi c) s =
    step07_Kmul Sfeat N inv_sN Phi c s.
Proof.
  intros Sfeat N inv_sN Phi c s.
  unfold step07_project, step07_embed, step07_Kmul, gram_from_Phi.
  assert (Hpull1 :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sfeat (fun t : nat => Phi t j * c t))) =
    inv_sN * sumN N (fun j : nat =>
      Phi s j * sumN Sfeat (fun t : nat => Phi t j * c t))).
  { transitivity
      (sumN N (fun j : nat =>
        inv_sN * (Phi s j * sumN Sfeat (fun t : nat => Phi t j * c t)))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite Hpull1.
  assert (Hsum2 :
    sumN N (fun j : nat =>
      Phi s j * sumN Sfeat (fun t : nat => Phi t j * c t)) =
    sumN N (fun j : nat =>
      sumN Sfeat (fun t : nat => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
  rewrite Hsum2.
  rewrite sumN_comm.
  assert (Hinner :
    forall t : nat,
      sumN N (fun j : nat => Phi s j * (Phi t j * c t)) =
      sumN N (fun j : nat => Phi s j * Phi t j) * c t).
  { intros t.
    transitivity
      (sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_r. }
  assert (Hsum3 :
    sumN Sfeat (fun t : nat =>
      sumN N (fun j : nat => Phi s j * (Phi t j * c t))) =
    sumN Sfeat (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht. exact (Hinner t). }
  rewrite Hsum3.
  replace (inv_sN * (inv_sN *
      sumN Sfeat (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)))
    with ((inv_sN * inv_sN) *
      sumN Sfeat (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)) by ring.
  rewrite <- (sumN_scale_l Sfeat (inv_sN * inv_sN)
    (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0089_step07_causal_saddle_reduction :
  forall (Sfeat N M : nat)
         (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi Psi : Mat) (c_w c_pi : Vec),
    S_collective_pair B_r
      (step07_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (step07_L0 LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (step07_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (step07_L0 LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (step07_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (step07_L0 LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r *
        (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
         LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
         LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
         LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
         LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
         LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)) -
      (1 / 2) *
        (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
         kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
         kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
         2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
         2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
         2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall s : nat,
      step07_project N inv_sN Phi
        (step07_embed Sfeat N inv_sN Phi c_w) s =
      step07_Kmul Sfeat N inv_sN Phi c_w s) /\
    (forall s : nat,
      step07_project M inv_sM Psi
        (step07_embed Sfeat M inv_sM Psi c_pi) s =
      step07_Kmul Sfeat M inv_sM Psi c_pi s).
Proof.
  intros.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Hpair [Htraj HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - unfold step07_OP, step07_L0. exact Htraj.
  - unfold step07_OP, step07_L0. exact Hpair.
  - unfold step07_OP, step07_L0. exact HAC.
  - intros s. exact (step07_kernel_projection_pointwise Sfeat N inv_sN Phi c_w s).
  - intros s. exact (step07_kernel_projection_pointwise Sfeat M inv_sM Psi c_pi s).
Qed.
