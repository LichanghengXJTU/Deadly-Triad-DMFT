From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0218_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat ->
       (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2 =
       - (9 / 32) * (xi q + (25 / 9) * tau q)^2
         + (25 / 18) * (tau q)^2)
    /\
    (forall q : nat, (q < Q)%nat ->
       ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2
       <= ln (5 / 4) + (25 / 18) * Btau^2)
    /\
    sumN Q (fun q : nat => wq q *
       exp (ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2))
       <= (5 / 4) * exp ((25 / 18) * Btau^2).
Proof.
  intros Q wq xi tau Btau Hw Hwq Habs HB.
  assert (Hident : forall q : nat, (q < Q)%nat ->
       (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2 =
       - (9 / 32) * (xi q + (25 / 9) * tau q)^2
         + (25 / 18) * (tau q)^2).
  { intros q Hq.
    field; repeat split; try lra; try nra. }
  assert (HlogBound : forall q : nat, (q < Q)%nat ->
       ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2
       <= ln (5 / 4) + (25 / 18) * Btau^2).
  { intros q Hq.
    pose proof (Habs q Hq) as Hqabs.
    assert (Htau2 : (tau q)^2 <= Btau^2).
    { unfold Rabs in Hqabs. destruct (Rcase_abs (tau q)); nra. }
    assert (Hcomp := Hident q Hq).
    set (u := xi q + (25 / 9) * tau q) in *.
    assert (Hsq : 0 <= u ^ 2) by (simpl; nra).
    assert (Hcoef9 : 0 <= 9 / 32).
    { unfold Rdiv. left. apply Rmult_lt_0_compat.
      - lra.
      - apply Rinv_0_lt_compat. lra. }
    assert (Hprod : 0 <= (9 / 32) * u ^ 2).
    { apply Rmult_le_pos; assumption. }
    assert (Hneg : - (9 / 32) * u ^ 2 <= 0).
    { replace (- (9 / 32) * u ^ 2)
        with (- ((9 / 32) * u ^ 2))
        by (field; repeat split; try lra; try nra).
      lra. }
    assert (Hcoef25 : 0 <= 25 / 18).
    { unfold Rdiv. left. apply Rmult_lt_0_compat.
      - lra.
      - apply Rinv_0_lt_compat. lra. }
    assert (HtauB : (25 / 18) * (tau q)^2 <= (25 / 18) * Btau^2).
    { apply Rmult_le_compat_l; assumption. }
    assert (Hpart : (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2
                    <= (25 / 18) * Btau^2).
    { rewrite Hcomp. lra. }
    lra. }
  assert (HexpBound : forall q : nat, (q < Q)%nat ->
       exp (ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2)
       <= (5 / 4) * exp ((25 / 18) * Btau^2)).
  { intros q Hq.
    set (L := ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2).
    set (U := ln (5 / 4) + (25 / 18) * Btau^2).
    assert (HLU : L <= U) by (unfold L, U; exact (HlogBound q Hq)).
    assert (Hexp_le : exp L <= exp U).
    { destruct (Rlt_le_dec L U) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (HUL : L = U) by lra.
        rewrite HUL. right. reflexivity. }
    assert (HexpU : exp U = (5 / 4) * exp ((25 / 18) * Btau^2)).
    { unfold U.
      rewrite exp_plus.
      rewrite (exp_ln (5 / 4)) by lra.
      reflexivity. }
    rewrite <- HexpU. exact Hexp_le. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hident.
  - exact HlogBound.
  - set (C := (5 / 4) * exp ((25 / 18) * Btau^2)).
    assert (Hdiff : 0 <= sumN Q (fun q : nat =>
        wq q * C - wq q *
          exp (ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2))).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwq q Hq).
      pose proof (HexpBound q Hq) as Hep.
      assert (Hle : wq q * exp (ln (5 / 4) + (xi q)^2 / 2
                    - (25 / 32) * (xi q + tau q)^2) <= wq q * C).
      { apply Rmult_le_compat_l; assumption. }
      lra. }
    pose proof (sumN_minus Q (fun q : nat => wq q * C)
      (fun q : nat => wq q * exp (ln (5 / 4) + (xi q)^2 / 2
                    - (25 / 32) * (xi q + tau q)^2))) as Hminus.
    rewrite Hminus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw in Hdiff.
    lra.
Qed.
