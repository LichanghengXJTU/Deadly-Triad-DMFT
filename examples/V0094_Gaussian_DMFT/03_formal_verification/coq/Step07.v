From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_apply_phi_scaled (S Np : nat) (scale : R) (Phi : Mat) (v : Vec) : Vec :=
  fun s => scale * sumN Np (fun j => Phi s j * v j).

Definition step07_apply_phiT (S Np : nat) (Phi : Mat) (u : Vec) : Vec :=
  fun j => sumN S (fun s => Phi s j * u s).

Definition step07_gram_apply (S Np : nat) (invN : R) (Phi : Mat) (u : Vec) : Vec :=
  fun s => sumN S (fun t => gram_from_Phi Np invN Phi s t * u t).

Lemma step07_kernel_span_projection_general :
  forall (S Np : nat) (inv : R) (Phi : Mat) (cwv : Vec) (s : nat),
    step07_apply_phi_scaled S Np inv Phi
      (fun j => inv * step07_apply_phiT S Np Phi cwv j) s
    = step07_gram_apply S Np (inv * inv) Phi cwv s.
Proof.
  intros S Np inv Phi cwv s.
  unfold step07_apply_phi_scaled, step07_apply_phiT, step07_gram_apply, gram_from_Phi.
  assert (H1 :
    inv * sumN Np (fun j => Phi s j * (inv * sumN S (fun t => Phi t j * cwv t)))
    = (inv * inv) * sumN Np (fun j => Phi s j * sumN S (fun t => Phi t j * cwv t))).
  { rewrite <- (sumN_scale_l Np inv
      (fun j => Phi s j * (inv * sumN S (fun t => Phi t j * cwv t)))).
    rewrite <- (sumN_scale_l Np (inv * inv)
      (fun j => Phi s j * sumN S (fun t => Phi t j * cwv t))).
    apply sumN_ext; intros j Hj; ring. }
  rewrite H1.
  assert (H2 :
    sumN Np (fun j => Phi s j * sumN S (fun t => Phi t j * cwv t))
    = sumN S (fun t => sumN Np (fun j => Phi s j * Phi t j) * cwv t)).
  { transitivity (sumN Np (fun j => sumN S (fun t => Phi s j * (Phi t j * cwv t)))).
    - apply sumN_ext; intros j Hj.
      rewrite <- (sumN_scale_l S (Phi s j) (fun t => Phi t j * cwv t)).
      apply sumN_ext; intros t Ht; ring.
    - rewrite sumN_comm.
      apply sumN_ext; intros t Ht.
      rewrite <- (sumN_scale_r Np (cwv t) (fun j => Phi s j * Phi t j)).
      apply sumN_ext; intros j Hj; ring. }
  rewrite H2.
  rewrite <- (sumN_scale_l S (inv * inv)
    (fun t => sumN Np (fun j => Phi s j * Phi t j) * cwv t)).
  apply sumN_ext; intros t Ht; ring.
Qed.

Lemma step07_kernel_span_projection :
  forall (S Np : nat) (inv : R) (Phi : Mat) (cwv : Vec),
    inv * inv = 1 / INR Np ->
    forall s : nat,
      step07_apply_phi_scaled S Np inv Phi
        (fun j => inv * step07_apply_phiT S Np Phi cwv j) s
      = step07_gram_apply S Np (1 / INR Np) Phi cwv s.
Proof.
  intros S Np inv Phi cwv Hinv s.
  rewrite <- Hinv.
  apply step07_kernel_span_projection_general.
Qed.

Theorem v0094_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
     = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
  /\ (forall (S Np : nat) (inv : R) (Phi : Mat) (cwv : Vec),
        inv * inv = 1 / INR Np ->
        forall s : nat,
          step07_apply_phi_scaled S Np inv Phi
            (fun j => inv * step07_apply_phiT S Np Phi cwv j) s
          = step07_gram_apply S Np (1 / INR Np) Phi cwv s).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - intros S Np inv Phi cwv Hinv s.
    exact (step07_kernel_span_projection S Np inv Phi cwv Hinv s).
Qed.
