From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step09_compact_canonical_identity :
  forall u v : R,
    (1 / 2) * v ^ 2 - (25 / 32) * (v + u) ^ 2 =
    - (9 / 32) * (v + (25 / 9) * u) ^ 2 + (25 / 18) * u ^ 2.
Proof.
  intros u v. field.
Qed.

Lemma Step09_compact_log_bound :
  forall u v B : R,
    Rabs u <= B ->
    ln (5 / 4) - (9 / 32) * (v + (25 / 9) * u) ^ 2 + (25 / 18) * u ^ 2 <=
    ln (5 / 4) + (25 / 18) * B ^ 2.
Proof.
  intros u v B Hbound.
  set (a := v + (25 / 9) * u).
  assert (Hsq_raw : u ^ 2 <= B ^ 2) by
    (unfold Rabs in Hbound; destruct (Rcase_abs u); nra).
  set (S := a ^ 2).
  set (U := u ^ 2).
  set (B2 := B ^ 2).
  assert (Hsq : U <= B2) by (unfold U, B2; exact Hsq_raw).
  assert (HS_mul : 0 <= a * a) by apply Rle_0_sqr.
  assert (Ha2 : a ^ 2 = a * a) by field.
  assert (HS : 0 <= S) by (unfold S; rewrite Ha2; exact HS_mul).
  assert (H9 : 0 <= (9 / 32) * S) by
    (apply Rmult_le_pos; [lra | exact HS]).
  assert (Hneg : - (9 / 32) * S <= 0) by lra.
  assert (Hadd : - (9 / 32) * S + (25 / 18) * U <= (25 / 18) * U) by lra.
  assert (Hscale : (25 / 18) * U <= (25 / 18) * B2) by
    (apply Rmult_le_compat_l; [lra | exact Hsq]).
  lra.
Qed.

Lemma Step09_compact_exp_bound :
  forall u v B : R,
    Rabs u <= B ->
    (5 / 4) *
      exp (- (9 / 32) * (v + (25 / 9) * u) ^ 2 + (25 / 18) * u ^ 2) <=
    (5 / 4) * exp ((25 / 18) * B ^ 2).
Proof.
  intros u v B Hbound.
  set (a := v + (25 / 9) * u).
  assert (Hsq_raw : u ^ 2 <= B ^ 2) by
    (unfold Rabs in Hbound; destruct (Rcase_abs u); nra).
  set (S := a ^ 2).
  set (U := u ^ 2).
  set (B2 := B ^ 2).
  assert (Hsq : U <= B2) by (unfold U, B2; exact Hsq_raw).
  assert (HS_mul : 0 <= a * a) by apply Rle_0_sqr.
  assert (Ha2 : a ^ 2 = a * a) by field.
  assert (HS : 0 <= S) by (unfold S; rewrite Ha2; exact HS_mul).
  assert (H9 : 0 <= (9 / 32) * S) by
    (apply Rmult_le_pos; [lra | exact HS]).
  assert (Hneg : - (9 / 32) * S <= 0) by lra.
  assert (Hadd : - (9 / 32) * S + (25 / 18) * U <= (25 / 18) * U) by lra.
  assert (Hscale : (25 / 18) * U <= (25 / 18) * B2) by
    (apply Rmult_le_compat_l; [lra | exact Hsq]).
  assert (HEF :
      - (9 / 32) * S + (25 / 18) * U <= (25 / 18) * B2) by lra.
  assert (Hexp :
      exp (- (9 / 32) * S + (25 / 18) * U) <=
      exp ((25 / 18) * B2)).
  {
    destruct (Rlt_le_dec
      (- (9 / 32) * S + (25 / 18) * U)
      ((25 / 18) * B2)) as [Hlt | Hge].
    - apply Rlt_le. apply exp_increasing. exact Hlt.
    - assert (Heq :
        - (9 / 32) * S + (25 / 18) * U = (25 / 18) * B2) by lra.
      rewrite Heq. right. reflexivity.
  }
  apply Rmult_le_compat_l; [lra | exact Hexp].
Qed.

Theorem v0055_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (B_tau : R),
    sumN Q wq = 1 ->
    (forall j : nat, (j < Q)%nat -> 0 <= wq j) ->
    (forall j : nat, (j < Q)%nat -> Rabs (tau j) <= B_tau) ->
    (forall u v : R,
        (1 / 2) * v ^ 2 - (25 / 32) * (v + u) ^ 2 =
        - (9 / 32) * (v + (25 / 9) * u) ^ 2 + (25 / 18) * u ^ 2) /\
    (forall u v B : R,
        Rabs u <= B ->
        ln (5 / 4) - (9 / 32) * (v + (25 / 9) * u) ^ 2 + (25 / 18) * u ^ 2 <=
        ln (5 / 4) + (25 / 18) * B ^ 2) /\
    (forall u v B : R,
        Rabs u <= B ->
        (5 / 4) *
          exp (- (9 / 32) * (v + (25 / 9) * u) ^ 2 + (25 / 18) * u ^ 2) <=
        (5 / 4) * exp ((25 / 18) * B ^ 2)) /\
    sumN Q
      (fun j : nat =>
         wq j *
         ((5 / 4) *
          exp (- (9 / 32) * (xi j + (25 / 9) * tau j) ^ 2 +
               (25 / 18) * (tau j) ^ 2)))
    <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2).
Proof.
  intros Q wq tau xi B_tau Hsum Hwq Htau.
  repeat match goal with |- _ /\ _ => split end.
  - intros u v. exact (Step09_compact_canonical_identity u v).
  - intros u v B HB. apply Step09_compact_log_bound; exact HB.
  - intros u v B HB. apply Step09_compact_exp_bound; exact HB.
  - set (C := (5 / 4) * exp ((25 / 18) * B_tau ^ 2)).
    set (val := fun j : nat =>
           (5 / 4) *
           exp (- (9 / 32) * (xi j + (25 / 9) * tau j) ^ 2 +
                (25 / 18) * (tau j) ^ 2)).
    set (S := sumN Q (fun j : nat => wq j * val j)).
    assert (Hpoint : forall j : nat, (j < Q)%nat -> val j <= C).
    {
      intros j Hj.
      unfold val, C.
      apply (Step09_compact_exp_bound (tau j) (xi j) B_tau).
      exact (Htau j Hj).
    }
    assert (Hdiff :
      0 <= sumN Q (fun j : nat => wq j * C - wq j * val j)).
    {
      apply sumN_nonneg_base.
      intros j Hj.
      specialize (Hwq j Hj).
      specialize (Hpoint j Hj).
      assert (Hprod : wq j * val j <= wq j * C).
      { apply Rmult_le_compat_l; [exact Hwq | exact Hpoint]. }
      nra.
    }
    rewrite sumN_minus in Hdiff.
    assert (HCS : sumN Q (fun j : nat => wq j * C) = C).
    {
      rewrite sumN_scale_r.
      rewrite Hsum.
      ring.
    }
    rewrite HCS in Hdiff.
    fold S in Hdiff.
    assert (Hfin : S <= C) by lra.
    exact Hfin.
Qed.
