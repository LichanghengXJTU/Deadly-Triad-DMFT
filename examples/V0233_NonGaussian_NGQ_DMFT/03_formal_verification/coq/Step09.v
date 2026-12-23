From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_D (sm sp : R) : R := sm ^ 2 - sp ^ 2.

Theorem v0233_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_v xi_v : nat -> R) (sigpi sigmu Btau : R),
    0 < sigpi ->
    0 < sigmu ->
    0 < step09_D sigmu sigpi ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau_v q) <= Btau) ->
    (forall (tau xi : R),
      - ((tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2)) + xi ^ 2 / 2
      =
      - (step09_D sigmu sigpi / (2 * sigpi ^ 2) *
          (xi + (sigmu / step09_D sigmu sigpi) * tau) ^ 2)
      + tau ^ 2 / (2 * step09_D sigmu sigpi))
    /\
    (forall (xi tau : R),
      (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
      =
      - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
      + (25 / 18) * tau ^ 2)
    /\
    (forall q, (q < Q)%nat ->
      ln (sigmu / sigpi)
      - ((tau_v q + sigmu * xi_v q) ^ 2 / (2 * sigpi ^ 2))
      + xi_v q ^ 2 / 2
      <=
      ln (sigmu / sigpi)
      + Btau ^ 2 / (2 * step09_D sigmu sigpi))
    /\
    (sumN Q (fun q =>
        wq q *
        (ln (sigmu / sigpi)
         - ((tau_v q + sigmu * xi_v q) ^ 2 / (2 * sigpi ^ 2))
         + xi_v q ^ 2 / 2))
     <=
     ln (sigmu / sigpi)
     + Btau ^ 2 / (2 * step09_D sigmu sigpi)).
Proof.
  intros Q wq tau_v xi_v sigpi sigmu Btau Hs_pi Hs_mu HDpos HB0
         Hw_nonneg Hw_sum Htau_b.

  assert (Hsigpi_sq_pos : 0 < sigpi * sigpi).
  { apply Rmult_lt_0_compat; [exact Hs_pi | exact Hs_pi]. }
  assert (Hsigpi2 : 0 < sigpi ^ 2).
  { replace (sigpi ^ 2) with (sigpi * sigpi) by ring; exact Hsigpi_sq_pos. }
  assert (Hsp2_pos : 0 < 2 * sigpi ^ 2).
  { apply Rmult_lt_0_compat; [lra | exact Hsigpi2]. }
  assert (HD : 0 < sigmu ^ 2 - sigpi ^ 2).
  { unfold step09_D in HDpos; exact HDpos. }

  assert (Hid : forall (tau xi : R),
      - ((tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2)) + xi ^ 2 / 2
      =
      - (step09_D sigmu sigpi / (2 * sigpi ^ 2) *
          (xi + (sigmu / step09_D sigmu sigpi) * tau) ^ 2)
      + tau ^ 2 / (2 * step09_D sigmu sigpi)).
  {
    intros tau xi.
    unfold step09_D.
    field; repeat match goal with |- _ /\ _ => split end;
      try (apply Rgt_not_eq; assumption); try nra; try lra.
  }

  assert (Hcan : forall (xi tau : R),
      (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
      =
      - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
      + (25 / 18) * tau ^ 2).
  {
    intros xi tau.
    field; repeat match goal with |- _ /\ _ => split end; try lra; try nra.
  }

  assert (Hpoint : forall q, (q < Q)%nat ->
      ln (sigmu / sigpi)
      - ((tau_v q + sigmu * xi_v q) ^ 2 / (2 * sigpi ^ 2))
      + xi_v q ^ 2 / 2
      <=
      ln (sigmu / sigpi)
      + Btau ^ 2 / (2 * step09_D sigmu sigpi)).
  {
    intros q Hq.
    specialize (Htau_b q Hq).
    set (L := ln (sigmu / sigpi)).
    set (C := Btau ^ 2 / (2 * step09_D sigmu sigpi)).
    set (A := ((tau_v q + sigmu * xi_v q) ^ 2 / (2 * sigpi ^ 2))).
    set (B := xi_v q ^ 2 / 2).
    assert (Hassoc : L - A + B = L + (- A + B)) by ring.
    rewrite Hassoc.
    unfold A, B.
    rewrite (Hid (tau_v q) (xi_v q)).

    set (u := xi_v q + (sigmu / step09_D sigmu sigpi) * tau_v q).
    set (coef := step09_D sigmu sigpi / (2 * sigpi ^ 2)).
    set (X := coef * u ^ 2).
    set (Tdiv := tau_v q ^ 2 / (2 * step09_D sigmu sigpi)).

    assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
    assert (Hcoef_pos : 0 < coef).
    {
      unfold coef, Rdiv.
      apply Rmult_lt_0_compat.
      - exact HDpos.
      - apply Rinv_0_lt_compat; exact Hsp2_pos.
    }
    assert (HX : 0 <= X).
    { unfold X; apply Rmult_le_pos; [left; exact Hcoef_pos | exact Hu2]. }
    assert (Hneg : - X <= 0) by lra.

    assert (Htau_sq : tau_v q ^ 2 <= Btau ^ 2).
    {
      unfold Rabs in Htau_b.
      destruct (Rcase_abs (tau_v q)); simpl in Htau_b; nra.
    }

    assert (H2D : 0 < 2 * step09_D sigmu sigpi).
    { apply Rmult_lt_0_compat; [lra | exact HDpos]. }

    assert (Hdiv : Tdiv <= C).
    {
      unfold Tdiv, C, Rdiv.
      apply Rmult_le_compat_r.
      - left; apply Rinv_0_lt_compat; exact H2D.
      - exact Htau_sq.
    }

    assert (Hadd1 : - X + Tdiv <= Tdiv).
    {
      assert (Hadd1_raw : - X + Tdiv <= 0 + Tdiv).
      { apply (Rplus_le_compat_r Tdiv (- X) 0 Hneg). }
      rewrite Rplus_0_l in Hadd1_raw.
      exact Hadd1_raw.
    }

    apply (Rplus_le_compat_l L (- X + Tdiv) C).
    apply (Rle_trans (- X + Tdiv) Tdiv C Hadd1 Hdiv).
  }

  assert (Hweighted :
      sumN Q (fun q =>
        wq q *
        (ln (sigmu / sigpi)
         - ((tau_v q + sigmu * xi_v q) ^ 2 / (2 * sigpi ^ 2))
         + xi_v q ^ 2 / 2))
      <=
      ln (sigmu / sigpi)
      + Btau ^ 2 / (2 * step09_D sigmu sigpi)).
  {
    set (L := ln (sigmu / sigpi)).
    set (C := Btau ^ 2 / (2 * step09_D sigmu sigpi)).
    set (Fstep := fun q : nat =>
      L - ((tau_v q + sigmu * xi_v q) ^ 2 / (2 * sigpi ^ 2))
      + xi_v q ^ 2 / 2).

    assert (HFpoint : forall q, (q < Q)%nat -> Fstep q <= L + C).
    {
      intros q Hq.
      unfold Fstep, L, C.
      exact (Hpoint q Hq).
    }

    assert (Hdiff :
      0 <= sumN Q (fun q => wq q * (L + C) - wq q * Fstep q)).
    {
      apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hw_nonneg q Hq).
      specialize (HFpoint q Hq).
      assert (Hdiffq : 0 <= (L + C) - Fstep q) by lra.
      replace (wq q * (L + C) - wq q * Fstep q)
        with (wq q * ((L + C) - Fstep q)) by ring.
      apply Rmult_le_pos.
      - exact Hw_nonneg.
      - exact Hdiffq.
    }

    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw_sum in Hdiff.
    rewrite Rmult_1_l in Hdiff.

    assert (Hs_le : sumN Q (fun q => wq q * Fstep q) <= L + C) by lra.
    unfold Fstep, L, C in Hs_le.
    unfold Fstep, L, C.
    exact Hs_le.
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hid.
  - exact Hcan.
  - exact Hpoint.
  - exact Hweighted.
Qed.
