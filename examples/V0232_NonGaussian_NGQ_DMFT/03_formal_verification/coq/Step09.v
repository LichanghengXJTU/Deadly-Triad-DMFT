From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0232_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq rho : nat -> R) (C tau xi : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> rho q <= C) ->
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2)
    /\ (sumN Q (fun q => wq q * rho q) <= C).
Proof.
  intros Q wq rho C tau xi Hsum Hwpos Hrho.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - field; repeat split; try lra; try nra.
  - assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * rho q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwpos q Hq).
      specialize (Hrho q Hq).
      assert (Hdiffq : 0 <= wq q * (C - rho q)).
      { apply Rmult_le_pos; [exact Hwpos | lra]. }
      replace (wq q * C - wq q * rho q) with (wq q * (C - rho q)) by ring.
      exact Hdiffq. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
