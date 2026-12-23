From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0238_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R)
         (sigpi sigmu Btau : R),
    0 < sigpi ->
    sigpi < sigmu ->
    0 < Btau ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall x t : R,
       (1 / 2) * x ^ 2 - (t + sigmu * x) ^ 2 / (2 * sigpi ^ 2)
       = (- ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)))
           * (x + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * t) ^ 2
         + t ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
    /\ (forall x t : R,
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2
       = (- (9 / 32)) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
    /\ (sumN Q
          (fun q : nat =>
             wq q * (ln (5 / 4)
                     - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
                     + (25 / 18) * tau q ^ 2))
        <= ln (5 / 4) + (25 / 18) * Btau ^ 2).
Proof.
  intros Q wq xi tau sigpi sigmu Btau Hsigpi Horder HB Hw Hw_nonneg Habs.
  repeat match goal with |- _ /\ _ => split end.
  - intros x t.
    assert (Hsigmu : 0 < sigmu) by lra.
    assert (Hdiff_pos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    field; repeat split; try lra; try nra.
  - intros x t.
    field; repeat split; try lra; try nra.
  - set (C := ln (5 / 4) + (25 / 18) * Btau ^ 2).
    assert (HC : forall q : nat, (q < Q)%nat ->
      ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
      + (25 / 18) * tau q ^ 2 <= C).
    { intros q Hq.
      specialize (Habs q Hq).
      assert (Htau_sq : tau q ^ 2 <= Btau ^ 2).
      { unfold Rabs in Habs.
        destruct (Rcase_abs (tau q)); nra. }
      assert (Hmul_tau :
        (25 / 18) * tau q ^ 2 <= (25 / 18) * Btau ^ 2).
      { apply Rmult_le_compat_l; [lra | exact Htau_sq]. }
      set (u := xi q + (25 / 9) * tau q).
      assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
      assert (Hneg : - ((9 / 32) * u ^ 2) <= 0).
      { assert (Hpos : 0 <= (9 / 32) * u ^ 2).
        { apply Rmult_le_pos; [lra | exact Hu2]. }
        lra. }
      unfold C.
      lra. }
    assert (Hdiff : 0 <= sumN Q
      (fun q : nat =>
         wq q * C - wq q *
           (ln (5 / 4)
            - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
            + (25 / 18) * tau q ^ 2))).
    { apply sumN_nonneg_base; intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hw_nonneg; exact Hq).
      assert (Hfq := HC q Hq).
      assert (Hprod : wq q *
        (ln (5 / 4)
         - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
         + (25 / 18) * tau q ^ 2) <= wq q * C).
      { apply Rmult_le_compat_l; [exact Hwq | exact Hfq]. }
      lra. }
    rewrite sumN_minus in Hdiff.
    rewrite (sumN_scale_r Q C wq) in Hdiff.
    rewrite Hw in Hdiff.
    lra.
Qed.
