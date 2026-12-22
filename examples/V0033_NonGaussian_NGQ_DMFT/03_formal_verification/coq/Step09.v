From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0033_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall q, (q < Q)%nat ->
       ln (5 / 4) - (25 / 32) * (xi q + tau q) ^ 2 + (1 / 2) * (xi q) ^ 2 =
       ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2)
    /\
    (forall q, (q < Q)%nat ->
       ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2
       <= ln (5 / 4) + (25 / 18) * Btau ^ 2)
    /\
    sumN Q (fun q : nat =>
       wq q * (ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2))
       <= ln (5 / 4) + (25 / 18) * Btau ^ 2.
Proof.
  intros Q wq tau xi Btau Hw Hsum Htau.
  assert (Hident : forall q, (q < Q)%nat ->
       ln (5 / 4) - (25 / 32) * (xi q + tau q) ^ 2 + (1 / 2) * (xi q) ^ 2 =
       ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2).
  { intros q Hq.
    field; repeat split; try lra; try nra. }
  assert (Hbound : forall q, (q < Q)%nat ->
       ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2
       <= ln (5 / 4) + (25 / 18) * Btau ^ 2).
  { intros q Hq.
    set (u := xi q + (25 / 9) * tau q).
    assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
    assert (Hc932 : 0 <= 9 / 32) by
      (unfold Rdiv; left; apply Rmult_lt_0_compat;
       [lra | apply Rinv_0_lt_compat; lra]).
    assert (Hterm : 0 <= (9 / 32) * u ^ 2) by
      (apply Rmult_le_pos; assumption).
    assert (Habs : Rabs (tau q) <= Btau) by (apply Htau; exact Hq).
    assert (Hsq : (tau q) ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Habs; destruct (Rcase_abs (tau q)); nra).
    assert (Hc2518 : 0 <= 25 / 18) by
      (unfold Rdiv; left; apply Rmult_lt_0_compat;
       [lra | apply Rinv_0_lt_compat; lra]).
    assert (Htau_scaled : (25 / 18) * (tau q) ^ 2 <= (25 / 18) * Btau ^ 2) by
      (apply Rmult_le_compat_l; [exact Hc2518 | exact Hsq]).
    lra. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hident.
  - exact Hbound.
  - set (C := ln (5 / 4) + (25 / 18) * Btau ^ 2).
    assert (Hdiff : 0 <= sumN Q (fun q : nat =>
        wq q * C -
        wq q * (ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2))).
    { apply sumN_nonneg_base. intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hw; exact Hq).
      set (e := ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 + (25 / 18) * (tau q) ^ 2).
      assert (Hbq : e <= C) by (unfold e, C; exact (Hbound q Hq)).
      replace (wq q * C - wq q * e) with (wq q * (C - e)) by ring.
      apply Rmult_le_pos; [exact Hwq | lra]. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
Qed.
