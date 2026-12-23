From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0248_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka aw1 aw2 ap1 ap2 : nat -> R),
    sumN B
      (fun b =>
         (kc b ^ 2) * (aw1 b * aw1 b)
       + (kc b * kc b) * (aw1 b * aw2 b)
       + (kc b * kc b) * (aw2 b * aw1 b)
       + (kc b ^ 2) * (aw2 b * aw2 b)
       + (ka b ^ 2) * (ap1 b * ap1 b)
       + (ka b * ka b) * (ap1 b * ap2 b)
       + (ka b * ka b) * (ap2 b * ap1 b)
       + (ka b ^ 2) * (ap2 b * ap2 b)
       + (kc b * ka b) * (aw1 b * ap1 b)
       + (kc b * ka b) * (aw1 b * ap2 b)
       + (kc b * ka b) * (aw2 b * ap1 b)
       + (kc b * ka b) * (aw2 b * ap2 b))
    =
    sumN B
      (fun b =>
         (kc b * aw1 b) * (kc b * aw1 b)
       + (kc b * aw1 b) * (kc b * aw2 b)
       + (kc b * aw2 b) * (kc b * aw1 b)
       + (kc b * aw2 b) * (kc b * aw2 b)
       + (ka b * ap1 b) * (ka b * ap1 b)
       + (ka b * ap1 b) * (ka b * ap2 b)
       + (ka b * ap2 b) * (ka b * ap1 b)
       + (ka b * ap2 b) * (ka b * ap2 b)
       + (kc b * aw1 b) * (ka b * ap1 b)
       + (kc b * aw1 b) * (ka b * ap2 b)
       + (kc b * aw2 b) * (ka b * ap1 b)
       + (kc b * aw2 b) * (ka b * ap2 b)).
Proof.
  intros B kc ka aw1 aw2 ap1 ap2.
  apply sumN_ext.
  intros b Hb.
  ring.
Qed.
