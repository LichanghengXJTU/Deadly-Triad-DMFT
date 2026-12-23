From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0165_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (xi tau : nat -> R) (Btau : R),
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    0 <= Btau ->
    (forall x t : R,
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
       -(9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
    /\
    (forall q : nat, (q < Q)%nat ->
       -(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
       (25 / 18) * tau q ^ 2 <= (25 / 18) * Btau ^ 2)
    /\
    sumN Q (fun q : nat =>
       wq q * (-(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
               (25 / 18) * tau q ^ 2))
       <= (25 / 18) * Btau ^ 2.
Proof.
  intros Q wq xi tau Btau Hw_nonneg Hsum Htau_bound HBtau_nonneg.
  assert (Hpoint : forall q : nat, (q < Q)%nat ->
      -(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
      (25 / 18) * tau q ^ 2 <= (25 / 18) * Btau ^ 2).
  { intros q Hq.
    pose proof (Htau_bound q Hq) as Habs.
    assert (Hsq : tau q ^ 2 <= Btau ^ 2).
    { unfold Rabs in Habs.
      destruct (Rcase_abs (tau q)) as [Hneg | Hpos]; nra. }
    set (y := xi q + (25 / 9) * tau q).
    assert (Hy2 : 0 <= y ^ 2) by nra.
    assert (Hc : 0 <= 25 / 18) by lra.
    assert (Htpart : (25 / 18) * tau q ^ 2 <= (25 / 18) * Btau ^ 2).
    { apply Rmult_le_compat_l; [exact Hc | exact Hsq]. }
    assert (Hterm : -(9 / 32) * y ^ 2 <= 0).
    { assert (Hc32 : 0 <= 9 / 32) by lra.
      assert (Hprod : 0 <= (9 / 32) * y ^ 2).
      { apply Rmult_le_pos; [exact Hc32 | exact Hy2]. }
      replace (-(9 / 32) * y ^ 2) with (- ((9 / 32) * y ^ 2))
        by (field; repeat split; try lra; try nra;
            try (apply Rgt_not_eq, sqrt_lt_R0; lra)).
      lra. }
    lra. }
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros x t.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - exact Hpoint.
  - assert (Hdiff : 0 <= sumN Q (fun q : nat =>
        wq q * ((25 / 18) * Btau ^ 2) -
        wq q * (-(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
                (25 / 18) * tau q ^ 2))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hw_nonneg q Hq) as Hwq.
      pose proof (Hpoint q Hq) as Hpq.
      assert (HD : 0 <= (25 / 18) * Btau ^ 2 -
          (-(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
           (25 / 18) * tau q ^ 2)) by lra.
      assert (Hprod : 0 <= wq q * ((25 / 18) * Btau ^ 2 -
          (-(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
           (25 / 18) * tau q ^ 2))).
      { apply Rmult_le_pos; [exact Hwq | exact HD]. }
      replace (wq q * ((25 / 18) * Btau ^ 2) -
          wq q * (-(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
                  (25 / 18) * tau q ^ 2))
        with (wq q * ((25 / 18) * Btau ^ 2 -
          (-(9 / 32) * (xi q + (25 / 9) * tau q) ^ 2 +
           (25 / 18) * tau q ^ 2)))
        by (field; repeat split; try lra; try nra;
            try (apply Rgt_not_eq, sqrt_lt_R0; lra)).
      exact Hprod. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
