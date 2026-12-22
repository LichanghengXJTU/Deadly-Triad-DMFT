From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step09_weighted_sumN_bound :
  forall (Q : nat) (wq f : nat -> R) (C : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> f q <= C) ->
    sumN Q (fun q => wq q * f q) <= C.
Proof.
  intros Q wq f C Hwpos Hwsum Hf.
  assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * f q)).
  { apply sumN_nonneg_base.
    intros q Hq.
    specialize (Hwpos q Hq).
    specialize (Hf q Hq).
    nra. }
  rewrite sumN_minus in Hdiff.
  rewrite sumN_scale_r in Hdiff.
  rewrite Hwsum in Hdiff.
  rewrite Rmult_1_l in Hdiff.
  lra.
Qed.

Theorem v0025_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (sig_mu sig_pi B_tau : R)
         (wq tau xi : nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    0 < sig_mu ^ 2 - sig_pi ^ 2 ->
    0 <= B_tau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= B_tau) ->
    (forall t x : R,
       x ^ 2 / 2 - (t + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2) =
       (- ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
          (x + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * t) ^ 2
       + t ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\ (forall t x : R,
       x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
       (- (9 / 32)) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
    /\ (forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi) +
       (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) <=
       ln (sig_mu / sig_pi) +
       B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\ sumN Q (fun q =>
         wq q *
         (ln (sig_mu / sig_pi) +
          (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)))) <=
       ln (sig_mu / sig_pi) +
       B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)).
Proof.
  intros Q sig_mu sig_pi B_tau wq tau xi Hsigpi Hsigmu HDelta HB Hwpos Hwsum Htau.
  assert (Hgen : forall t x : R,
       x ^ 2 / 2 - (t + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2) =
       (- ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
          (x + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * t) ^ 2
       + t ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros t x. field; repeat split; try lra; try nra. }
  assert (Hcan : forall t x : R,
       x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
       (- (9 / 32)) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2).
  { intros t x. field; repeat split; try lra; try nra. }
  assert (Hper : forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi) +
       (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) <=
       ln (sig_mu / sig_pi) +
       B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros q Hq.
    rewrite (Hgen (tau q) (xi q)).
    set (u := xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hcoef : 0 <= (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
    { unfold Rdiv. left. apply Rmult_lt_0_compat.
      - exact HDelta.
      - apply Rinv_0_lt_compat. nra. }
    assert (Hterm : (- ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) * u ^ 2 <= 0).
    { rewrite <- (Rmult_0_l (u ^ 2)).
      apply Rmult_le_compat_r.
      - exact Hu2.
      - lra. }
    assert (Hsq : tau q ^ 2 <= B_tau ^ 2).
    { assert (Habs := Htau q Hq).
      unfold Rabs in Habs.
      destruct (Rcase_abs (tau q)); nra. }
    assert (Hdiv : tau q ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) <=
                   B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. nra.
      - exact Hsq. }
    lra. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hgen.
  - exact Hcan.
  - exact Hper.
  - apply (Step09_weighted_sumN_bound Q wq
      (fun q => ln (sig_mu / sig_pi) +
        (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)))
      (ln (sig_mu / sig_pi) +
        B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    + exact Hwpos.
    + exact Hwsum.
    + exact Hper.
Qed.
