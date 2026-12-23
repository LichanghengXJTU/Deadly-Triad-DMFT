From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0167_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc_b ka_b : R) (dw dp : nat -> R),
    sumN B (fun b => (kc_b * dw b) * (kc_b * dw b)) / INR B =
      ((kc_b ^ 2) / INR B) * sumN B (fun b => dw b * dw b) /\
    sumN B (fun b => (ka_b * dp b) * (ka_b * dp b)) / INR B =
      ((ka_b ^ 2) / INR B) * sumN B (fun b => dp b * dp b) /\
    sumN B (fun b => (kc_b * dw b) * (ka_b * dp b)) / INR B =
      ((kc_b * ka_b) / INR B) * sumN B (fun b => dw b * dp b).
Proof.
  intros B kc_b ka_b dw dp.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - assert (Hsum :
      sumN B (fun b => (kc_b * dw b) * (kc_b * dw b)) =
      (kc_b ^ 2) * sumN B (fun b => dw b * dw b)).
    { transitivity (sumN B (fun b => (kc_b ^ 2) * (dw b * dw b))).
      - apply sumN_ext. intros b Hb. ring.
      - rewrite sumN_scale_l. reflexivity. }
    rewrite Hsum.
    unfold Rdiv.
    ring.
  - assert (Hsum :
      sumN B (fun b => (ka_b * dp b) * (ka_b * dp b)) =
      (ka_b ^ 2) * sumN B (fun b => dp b * dp b)).
    { transitivity (sumN B (fun b => (ka_b ^ 2) * (dp b * dp b))).
      - apply sumN_ext. intros b Hb. ring.
      - rewrite sumN_scale_l. reflexivity. }
    rewrite Hsum.
    unfold Rdiv.
    ring.
  - assert (Hsum :
      sumN B (fun b => (kc_b * dw b) * (ka_b * dp b)) =
      (kc_b * ka_b) * sumN B (fun b => dw b * dp b)).
    { transitivity (sumN B (fun b => (kc_b * ka_b) * (dw b * dp b))).
      - apply sumN_ext. intros b Hb. ring.
      - rewrite sumN_scale_l. reflexivity. }
    rewrite Hsum.
    unfold Rdiv.
    ring.
Qed.
