From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_f_eta (M : nat) (eta : Vec) (psi : nat -> Vec) (b : nat) : R :=
  1 + dot M eta (psi b) / sqrt (INR M).

Theorem v0193_ngq_step05_trace_Q_parameters :
  forall (B M : nat) (eta : Vec) (psi : nat -> Vec)
         (Fb : nat -> R) (u v : R),
    (0 < B)%nat ->
    (1 / INR B) *
      sumN B (fun b : nat =>
        (Fb b * u + Step05_f_eta M eta psi b * v) *
        (Fb b * u + Step05_f_eta M eta psi b * v))
    = ((1 / INR B) * sumN B (fun b : nat => Fb b * Fb b)) * u ^ 2
      + 2 * ((1 / INR B) * sumN B (fun b : nat => Fb b * Step05_f_eta M eta psi b)) * u * v
      + ((1 / INR B) * sumN B (fun b : nat => Step05_f_eta M eta psi b * Step05_f_eta M eta psi b)) * v ^ 2.
Proof.
  intros B M eta psi Fb u v HB.
  remember (Step05_f_eta M eta psi) as f eqn:Hf.
  remember (1 / INR B) as r eqn:Hr.
  assert (Hpoly :
    sumN B (fun b : nat =>
      (Fb b * u + f b * v) * (Fb b * u + f b * v))
    = sumN B (fun b : nat =>
        (Fb b * Fb b) * u ^ 2
      + (Fb b * f b) * (2 * u * v)
      + (f b * f b) * v ^ 2)).
  { apply sumN_ext. intros b Hb_lt. ring. }
  rewrite Hpoly.
  repeat rewrite sumN_plus.
  repeat rewrite sumN_scale_r.
  ring.
Qed.
