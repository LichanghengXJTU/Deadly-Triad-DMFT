From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step09_v0045_general_completion :
  forall xi tau sigpi sigmu : R,
    0 < sigpi ->
    sigpi < sigmu ->
    - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2 =
    - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
        (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2
      + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)).
Proof.
  intros xi tau sigpi sigmu Hsig Hlt.
  assert (H2 : 2 <> 0) by lra.
  assert (Hsigpi : sigpi <> 0).
  { apply Rgt_not_eq. exact Hsig. }
  assert (Hsigpi2 : sigpi ^ 2 <> 0).
  { apply Rgt_not_eq. nra. }
  assert (H2sigpi2 : 2 * sigpi ^ 2 <> 0).
  { apply Rgt_not_eq. nra. }
  assert (Hdiff : sigmu ^ 2 - sigpi ^ 2 <> 0).
  { apply Rgt_not_eq. nra. }
  assert (H2diff : 2 * (sigmu ^ 2 - sigpi ^ 2) <> 0).
  { apply Rgt_not_eq. nra. }
  field; repeat split; assumption.
Qed.

Lemma step09_v0045_canonical_completion :
  forall xi tau : R,
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 =
    - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2.
Proof.
  intros xi tau.
  assert (H2 : 2 <> 0) by lra.
  assert (H32 : 32 <> 0) by lra.
  assert (H9 : 9 <> 0) by lra.
  assert (H18 : 18 <> 0) by lra.
  field; repeat split; assumption.
Qed.

Lemma step09_v0045_exp_le :
  forall a b : R, a <= b -> exp a <= exp b.
Proof.
  intros a b Hab.
  destruct (Rlt_le_dec a b) as [Hlt | Hge].
  - left. apply exp_increasing. exact Hlt.
  - assert (Heq : a = b) by lra.
    rewrite Heq. right. reflexivity.
Qed.

Theorem v0045_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq rho : nat -> R) (xi tau sigpi sigmu Btau : R),
    0 < sigpi ->
    sigpi < sigmu ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat ->
      rho q = (5 / 4) * exp (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2)) ->
    Rabs tau <= Btau ->
    (
      - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
      =
      - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
          (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
    )
    /\
    (
      xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      =
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2
    )
    /\
    (
      - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
      <=
      tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
    )
    /\
    (
      forall q, (q < Q)%nat ->
        rho q <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)
    )
    /\
    (
      sumN Q (fun q => wq q * rho q)
      <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)
    ).
Proof.
  intros Q wq rho xi tau sigpi sigmu Btau
         Hsigpi Hlt Hwq_nonneg Hwq_sum Hrho Htau.
  assert (H_pointwise :
    forall q, (q < Q)%nat ->
      rho q <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
  { intros q Hq.
    rewrite (Hrho q Hq).
    rewrite (step09_v0045_canonical_completion xi tau).
    assert (Hsq_nonneg : 0 <= (xi + (25 / 9) * tau) ^ 2).
    { apply pow2_ge_0. }
    assert (Hcoef_nonneg : 0 <= 9 / 32) by lra.
    assert (Hprod_nonneg : 0 <= (9 / 32) * (xi + (25 / 9) * tau) ^ 2).
    { apply Rmult_le_pos; [exact Hcoef_nonneg | exact Hsq_nonneg]. }
    assert (Hneg_term : - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 <= 0).
    { replace (- (9 / 32) * (xi + (25 / 9) * tau) ^ 2)
        with (- ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)) by ring.
      lra. }
    assert (Hsqtau : tau ^ 2 <= Btau ^ 2).
    { unfold Rabs in Htau. destruct (Rcase_abs tau); nra. }
    assert (Htau_le : (25 / 18) * tau ^ 2 <= (25 / 18) * Btau ^ 2).
    { apply Rmult_le_compat_l; [lra | exact Hsqtau]. }
    assert (HEle :
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2
      <= (25 / 18) * Btau ^ 2).
    { lra. }
    assert (HEexp :
      exp (- (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2)
      <= exp ((25 / 18) * Btau ^ 2)).
    { apply step09_v0045_exp_le. exact HEle. }
    apply Rmult_le_compat_l; [lra | exact HEexp]. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (step09_v0045_general_completion xi tau sigpi sigmu Hsigpi Hlt).
  - exact (step09_v0045_canonical_completion xi tau).
  - rewrite (step09_v0045_general_completion xi tau sigpi sigmu Hsigpi Hlt).
    assert (HD : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    set (C := (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
    set (U0 := xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau).
    assert (HC : 0 < C).
    { unfold C. unfold Rdiv. apply Rmult_lt_0_compat.
      - exact HD.
      - apply Rinv_0_lt_compat. nra. }
    assert (HU0 : 0 <= U0 ^ 2) by apply pow2_ge_0.
    assert (Hprod : 0 <= C * U0 ^ 2).
    { apply Rmult_le_pos; [left; exact HC | exact HU0]. }
    assert (Hterm : - C * U0 ^ 2 <= 0).
    { replace (- C * U0 ^ 2) with (- (C * U0 ^ 2)) by ring.
      lra. }
    lra.
  - exact H_pointwise.
  - set (U := (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
    assert (Hdiff :
      0 <= sumN Q (fun q => wq q * U - wq q * rho q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hw : 0 <= wq q) by exact (Hwq_nonneg q Hq).
      assert (HrU : rho q <= U) by exact (H_pointwise q Hq).
      assert (HUminus : 0 <= U - rho q) by lra.
      assert (Hprodq : 0 <= wq q * (U - rho q)).
      { apply Rmult_le_pos; [exact Hw | exact HUminus]. }
      replace (wq q * U - wq q * rho q)
        with (wq q * (U - rho q)) by ring.
      exact Hprodq. }
    rewrite sumN_minus, sumN_scale_r, Hwq_sum in Hdiff.
    lra.
Qed.
