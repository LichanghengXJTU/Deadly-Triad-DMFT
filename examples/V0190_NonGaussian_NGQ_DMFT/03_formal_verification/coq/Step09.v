From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_logrho (tau xi : R) : R :=
  ln (5 / 4) + (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2.

Lemma step09_exp_le : forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y Hle.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - left. apply exp_increasing. exact Hlt.
  - assert (Heq : x = y) by lra.
    rewrite Heq. right. reflexivity.
Qed.

Lemma step09_pointwise_bound : forall (t x B : R),
  Rabs t <= B ->
  exp (step09_logrho t x) <= (5 / 4) * exp ((25 / 18) * B ^ 2).
Proof.
  intros t x B HB.
  assert (Hlog : step09_logrho t x =
      ln (5 / 4) - (9 / 32) * (x + (25 / 9) * t) ^ 2
      + (25 / 18) * t ^ 2).
  { unfold step09_logrho. field; repeat split; try lra. }
  assert (Hsq0 : 0 <= (x + (25 / 9) * t) ^ 2).
  { replace ((x + (25 / 9) * t) ^ 2)
       with ((x + (25 / 9) * t) * (x + (25 / 9) * t))
       by (field; repeat split; try lra).
    apply Rle_0_sqr. }
  assert (Hsq : 0 <= (9 / 32) * (x + (25 / 9) * t) ^ 2).
  { apply Rmult_le_pos; [lra | exact Hsq0]. }
  assert (HBge : 0 <= B).
  { pose proof (Rabs_pos t); lra. }
  assert (Ht2 : t ^ 2 <= B ^ 2).
  { unfold Rabs in HB. destruct (Rcase_abs t); nra. }
  assert (Htau2 : (25 / 18) * t ^ 2 <= (25 / 18) * B ^ 2).
  { apply Rmult_le_compat_l; [lra | exact Ht2]. }
  assert (Hlogub : step09_logrho t x <= ln (5 / 4) + (25 / 18) * B ^ 2).
  { rewrite Hlog. lra. }
  assert (Hexp1 : exp (step09_logrho t x)
      <= exp (ln (5 / 4) + (25 / 18) * B ^ 2)).
  { apply step09_exp_le; exact Hlogub. }
  rewrite exp_plus in Hexp1.
  assert (Hln : exp (ln (5 / 4)) = 5 / 4).
  { apply exp_ln; lra. }
  rewrite Hln in Hexp1.
  exact Hexp1.
Qed.

Lemma step09_weighted_bound :
  forall (Q : nat) (wq r : nat -> R) (B : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> r q <= B) ->
    sumN Q (fun q => wq q * r q) <= B.
Proof.
  intros Q wq r B Hsum Hnn Hle.
  assert (Hdiff : 0 <= sumN Q (fun q => wq q * B - wq q * r q)).
  { apply sumN_nonneg_base.
    intros q Hq.
    specialize (Hnn q Hq).
    specialize (Hle q Hq).
    replace (wq q * B - wq q * r q) with (wq q * (B - r q)) by ring.
    apply Rmult_le_pos; [exact Hnn | lra]. }
  rewrite sumN_minus in Hdiff.
  rewrite sumN_scale_r in Hdiff.
  replace (sumN Q (fun q => wq q)) with (sumN Q wq) in Hdiff by reflexivity.
  rewrite Hsum in Hdiff.
  lra.
Qed.

Theorem v0190_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (t x : R),
      (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
      - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
    /\ (forall t x,
      step09_logrho t x =
      ln (5 / 4) - (9 / 32) * (x + (25 / 9) * t) ^ 2
      + (25 / 18) * t ^ 2)
    /\ (forall (t x B : R),
      Rabs t <= B ->
      exp (step09_logrho t x) <= (5 / 4) * exp ((25 / 18) * B ^ 2))
    /\ (sumN Q (fun q => wq q * exp (step09_logrho (tau q) (xi q)))
        <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
Proof.
  intros Q wq tau xi Btau Hsum Hnn Htau.
  repeat match goal with |- _ /\ _ => split end.
  - intros t x. field; repeat split; try lra.
  - intros t x. unfold step09_logrho. field; repeat split; try lra.
  - intros t x B HB. apply step09_pointwise_bound. exact HB.
  - apply (step09_weighted_bound Q wq
      (fun q => exp (step09_logrho (tau q) (xi q)))
      ((5 / 4) * exp ((25 / 18) * Btau ^ 2))).
    + exact Hsum.
    + exact Hnn.
    + intros q Hq. apply step09_pointwise_bound. apply Htau. exact Hq.
Qed.
