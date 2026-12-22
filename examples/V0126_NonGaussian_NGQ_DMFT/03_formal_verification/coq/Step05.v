From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0126_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka uw up : nat -> R),
    (1 / INR B) * sumN B (fun b => kc b ^ 2 * uw b ^ 2)
    + 2 * ((1 / INR B) * sumN B (fun b => kc b * ka b * uw b * up b))
    + (1 / INR B) * sumN B (fun b => ka b ^ 2 * up b ^ 2)
    = (1 / INR B) * sumN B (fun b => (kc b * uw b + ka b * up b) ^ 2).
Proof.
  intros B kc ka uw up.
  assert (Hsum :
    sumN B (fun b => kc b ^ 2 * uw b ^ 2)
    + 2 * sumN B (fun b => kc b * ka b * uw b * up b)
    + sumN B (fun b => ka b ^ 2 * up b ^ 2)
    = sumN B (fun b => (kc b * uw b + ka b * up b) ^ 2)).
  { rewrite <- (sumN_scale_l B 2 (fun b => kc b * ka b * uw b * up b)).
    rewrite <- (sumN_plus B
      (fun b => kc b ^ 2 * uw b ^ 2)
      (fun b => 2 * (kc b * ka b * uw b * up b))).
    rewrite <- (sumN_plus B
      (fun b => kc b ^ 2 * uw b ^ 2 + 2 * (kc b * ka b * uw b * up b))
      (fun b => ka b ^ 2 * up b ^ 2)).
    apply sumN_ext.
    intros b Hb.
    ring.
  }
  remember (1 / INR B) as a eqn:Ha.
  transitivity (a * (sumN B (fun b => kc b ^ 2 * uw b ^ 2)
                    + 2 * sumN B (fun b => kc b * ka b * uw b * up b)
                    + sumN B (fun b => ka b ^ 2 * up b ^ 2))).
  - ring.
  - rewrite Hsum. ring.
Qed.
