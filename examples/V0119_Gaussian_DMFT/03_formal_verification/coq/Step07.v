From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0119_step07_causal_saddle_reduction
  (N M Sdim : nat)
  (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi Psi : Mat) (cw_vec cpi_vec : Vec) :
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
  = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  (forall s : nat, (s < Sdim)%nat ->
    sumN N (fun j => inv_sN * Phi s j *
      (inv_sN * sumN Sdim (fun t => Phi t j * cw_vec t)))
    = sumN Sdim (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_vec t)) /\
  (forall s : nat, (s < Sdim)%nat ->
    sumN M (fun j => inv_sM * Psi s j *
      (inv_sM * sumN Sdim (fun t => Psi t j * cpi_vec t)))
    = sumN Sdim (fun t =>
        gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpi_vec t)).
Proof.
  intros.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - intros s Hs.
    transitivity (sumN N (fun j => sumN Sdim (fun t =>
      (inv_sN * Phi s j) * (inv_sN * (Phi t j * cw_vec t))))).
    + apply sumN_ext; intros j _.
      rewrite <- (sumN_scale_l Sdim inv_sN (fun t => Phi t j * cw_vec t)).
      rewrite <- (sumN_scale_l Sdim (inv_sN * Phi s j)
        (fun t => inv_sN * (Phi t j * cw_vec t))).
      reflexivity.
    + rewrite (sumN_comm N Sdim (fun j t =>
        (inv_sN * Phi s j) * (inv_sN * (Phi t j * cw_vec t)))).
      apply sumN_ext; intros t _.
      unfold gram_from_Phi.
      rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
        (fun j => Phi s j * Phi t j)).
      rewrite <- (sumN_scale_r N (cw_vec t)
        (fun j => (inv_sN * inv_sN) * (Phi s j * Phi t j))).
      apply sumN_ext; intros j _.
      ring.
  - intros s Hs.
    transitivity (sumN M (fun j => sumN Sdim (fun t =>
      (inv_sM * Psi s j) * (inv_sM * (Psi t j * cpi_vec t))))).
    + apply sumN_ext; intros j _.
      rewrite <- (sumN_scale_l Sdim inv_sM (fun t => Psi t j * cpi_vec t)).
      rewrite <- (sumN_scale_l Sdim (inv_sM * Psi s j)
        (fun t => inv_sM * (Psi t j * cpi_vec t))).
      reflexivity.
    + rewrite (sumN_comm M Sdim (fun j t =>
        (inv_sM * Psi s j) * (inv_sM * (Psi t j * cpi_vec t)))).
      apply sumN_ext; intros t _.
      unfold gram_from_Phi.
      rewrite <- (sumN_scale_l M (inv_sM * inv_sM)
        (fun j => Psi s j * Psi t j)).
      rewrite <- (sumN_scale_r M (cpi_vec t)
        (fun j => (inv_sM * inv_sM) * (Psi s j * Psi t j))).
      apply sumN_ext; intros j _.
      ring.
Qed.
