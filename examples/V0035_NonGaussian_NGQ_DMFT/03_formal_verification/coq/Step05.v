From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_r_w (kc rho Delta : nat -> R) (b : nat) : R :=
  kc b * rho b * Delta b.

Definition step05_r_pi (ka rho Delta q : nat -> R) (b : nat) : R :=
  ka b * rho b * Delta b * q b.

Theorem v0035_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka rho Delta q : nat -> R),
    (sumN B (fun b => step05_r_w kc rho Delta b * step05_r_w kc rho Delta b)
       = sumN B (fun b => kc b ^ 2 * (rho b * Delta b) ^ 2)) /\
    (sumN B (fun b => step05_r_pi ka rho Delta q b * step05_r_pi ka rho Delta q b)
       = sumN B (fun b => ka b ^ 2 * (rho b * Delta b) ^ 2 * q b ^ 2)) /\
    (sumN B (fun b => step05_r_w kc rho Delta b * step05_r_pi ka rho Delta q b)
       = sumN B (fun b => kc b * ka b * (rho b * Delta b) ^ 2 * q b)).
Proof.
  intros B kc ka rho Delta q.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext. intros b Hb. unfold step05_r_w. ring.
  - apply sumN_ext. intros b Hb. unfold step05_r_pi. ring.
  - apply sumN_ext. intros b Hb. unfold step05_r_w, step05_r_pi. ring.
Qed.
