From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_E (smu spi xi tau : R) : R :=
  xi ^ 2 / 2 - (tau + smu * xi) ^ 2 / (2 * spi ^ 2).

Theorem v0152_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (xi tau : nat -> R)
         (smu spi Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    0 < spi ->
    spi < smu ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall x t : R,
       step09_E smu spi x t =
       - ((smu ^ 2 - spi ^ 2) / (2 * spi ^ 2)) *
           (x + (smu / (smu ^ 2 - spi ^ 2)) * t) ^ 2 +
         t ^ 2 / (2 * (smu ^ 2 - spi ^ 2))) /\
    (forall x t : R,
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
       - (9 / 32) * (x + (25 / 9) * t) ^ 2 +
         (25 / 18) * t ^ 2) /\
    (forall q : nat, (q < Q)%nat ->
       step09_E smu spi (xi q) (tau q) <=
       Btau ^ 2 / (2 * (smu ^ 2 - spi ^ 2))) /\
    (sumN Q (fun q : nat =>
        wq q * step09_E smu spi (xi q) (tau q)) <=
       Btau ^ 2 / (2 * (smu ^ 2 - spi ^ 2))).
Proof.
  intros Q wq xi tau smu spi Btau Hw Hwq Hspi Hsmu HB Htau.
  assert (Hgen : forall x t : R,
       step09_E smu spi x t =
       - ((smu ^ 2 - spi ^ 2) / (2 * spi ^ 2)) *
           (x + (smu / (smu ^ 2 - spi ^ 2)) * t) ^ 2 +
         t ^ 2 / (2 * (smu ^ 2 - spi ^ 2))).
  { intros x t.
    unfold step09_E.
    assert (Hspi0 : spi <> 0) by lra.
    assert (Hsmu_pos : 0 < smu) by lra.
    assert (HDpos : 0 < smu ^ 2 - spi ^ 2) by nra.
    assert (HD0 : smu ^ 2 - spi ^ 2 <> 0) by
      (apply Rgt_not_eq; exact HDpos).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra). }
  assert (Hcanon : forall x t : R,
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
       - (9 / 32) * (x + (25 / 9) * t) ^ 2 +
         (25 / 18) * t ^ 2).
  { intros x t.
    field; repeat split; try lra; try nra. }
  assert (Hbound : forall q : nat, (q < Q)%nat ->
       step09_E smu spi (xi q) (tau q) <=
       Btau ^ 2 / (2 * (smu ^ 2 - spi ^ 2))).
  { intros q Hq.
    assert (Hsmu_pos : 0 < smu) by lra.
    assert (HDpos : 0 < smu ^ 2 - spi ^ 2) by nra.
    specialize (Htau q Hq) as Habs.
    assert (Hsq : (tau q) ^ 2 <= Btau ^ 2).
    { unfold Rabs in Habs.
      destruct (Rcase_abs (tau q)); nra. }
    assert (Hdiv :
       (tau q) ^ 2 / (2 * (smu ^ 2 - spi ^ 2)) <=
       Btau ^ 2 / (2 * (smu ^ 2 - spi ^ 2))).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left; apply Rinv_0_lt_compat; nra.
      - exact Hsq. }
    pose proof (Hgen (xi q) (tau q)) as HEq.
    rewrite HEq.
    set (A := (smu ^ 2 - spi ^ 2) / (2 * spi ^ 2)).
    set (Y := xi q + (smu / (smu ^ 2 - spi ^ 2)) * tau q).
    set (T := (tau q) ^ 2 / (2 * (smu ^ 2 - spi ^ 2))).
    change (T <= Btau ^ 2 / (2 * (smu ^ 2 - spi ^ 2))) in Hdiv.
    assert (HA : 0 <= A).
    { unfold A; unfold Rdiv.
      apply Rmult_le_pos.
      - lra.
      - left; apply Rinv_0_lt_compat; nra. }
    assert (HY2 : 0 <= Y ^ 2) by nra.
    assert (HAY : 0 <= A * Y ^ 2) by
      (apply Rmult_le_pos; assumption).
    assert (Hneg : - (A * Y ^ 2) <= 0) by lra.
    assert (Hstep : - A * Y ^ 2 + T <= T).
    { replace (- A * Y ^ 2 + T) with (- (A * Y ^ 2) + T) by ring.
      assert (Htmp : - (A * Y ^ 2) + T <= 0 + T).
      { apply Rplus_le_compat_r; exact Hneg. }
      replace (0 + T) with T in Htmp by ring.
      exact Htmp. }
    apply Rle_trans with (r2 := T); [exact Hstep | exact Hdiv]. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hgen.
  - exact Hcanon.
  - exact Hbound.
  - set (C := Btau ^ 2 / (2 * (smu ^ 2 - spi ^ 2))).
    assert (Hdiff : 0 <=
      sumN Q
        (fun q : nat =>
           wq q * C -
           wq q * step09_E smu spi (xi q) (tau q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hwq q Hq) as Hwqq.
      specialize (Hbound q Hq) as HEb.
      change (step09_E smu spi (xi q) (tau q) <= C) in HEb.
      set (E_q := step09_E smu spi (xi q) (tau q)).
      change (E_q <= C) in HEb.
      assert (Hnonneg : 0 <= C - E_q) by lra.
      assert (Hprod : 0 <= wq q * (C - E_q)) by
        (apply Rmult_le_pos; assumption).
      replace (wq q * C - wq q * E_q)
        with (wq q * (C - E_q)) by ring.
      exact Hprod. }
    rewrite sumN_minus, sumN_scale_r, Hw in Hdiff.
    lra.
Qed.
