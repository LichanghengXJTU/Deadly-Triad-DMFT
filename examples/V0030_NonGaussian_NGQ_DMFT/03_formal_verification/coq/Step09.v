From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_gen_exponent (sig_pi sig_mu tau xi : R) : R :=
  - (((tau + sig_mu * xi) * (tau + sig_mu * xi)) / (2 * (sig_pi * sig_pi))) + (xi * xi) / 2.

Definition Step09_gen_completed (sig_pi sig_mu tau xi : R) : R :=
  - ((sig_mu * sig_mu - sig_pi * sig_pi) / (2 * (sig_pi * sig_pi)) *
       ((xi + (sig_mu / (sig_mu * sig_mu - sig_pi * sig_pi)) * tau) *
        (xi + (sig_mu / (sig_mu * sig_mu - sig_pi * sig_pi)) * tau)))
  + (tau * tau) / (2 * (sig_mu * sig_mu - sig_pi * sig_pi)).

Definition Step09_log_lhs (xi tau : R) : R :=
  (1 / 2) * xi * xi - (25 / 32) * ((xi + tau) * (xi + tau)).

Definition Step09_log_rhs (xi tau : R) : R :=
  - ((9 / 32) * ((xi + (25 / 9) * tau) * (xi + (25 / 9) * tau)))
  + (25 / 18) * (tau * tau).

Lemma Step09_general_identity :
  forall sig_pi sig_mu tau xi : R,
    0 < sig_pi ->
    sig_pi < sig_mu ->
    Step09_gen_exponent sig_pi sig_mu tau xi =
    Step09_gen_completed sig_pi sig_mu tau xi.
Proof.
  intros sig_pi sig_mu tau xi Hspi Hsm.
  unfold Step09_gen_exponent, Step09_gen_completed.
  field; repeat match goal with |- _ /\ _ => split end; try lra; try nra.
Qed.

Lemma Step09_canonical_identity :
  forall xi tau : R,
    Step09_log_lhs xi tau = Step09_log_rhs xi tau.
Proof.
  intros xi tau.
  unfold Step09_log_lhs, Step09_log_rhs.
  field; repeat match goal with |- _ /\ _ => split end; try lra; try nra.
Qed.

Lemma Step09_sub_le :
  forall a b : R, 0 <= a - b -> b <= a.
Proof.
  intros a b H.
  apply (Rplus_le_compat_r b) in H.
  rewrite Rplus_0_l in H.
  replace (a - b + b) with a in H by ring.
  exact H.
Qed.

Lemma Step09_canonical_bound :
  forall xi tau Btau : R,
    Rabs tau <= Btau ->
    Step09_log_lhs xi tau <= (25 / 18) * (Btau * Btau).
Proof.
  intros xi tau Btau Habs.
  rewrite (Step09_canonical_identity xi tau).
  unfold Step09_log_rhs.
  set (u := xi + (25 / 9) * tau).
  assert (Hu : 0 <= u * u).
  { apply Rle_0_sqr. }
  assert (Hcoef : 0 <= 9 / 32).
  { apply Rlt_le. unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat; lra. }
  assert (Hprod : 0 <= (9 / 32) * (u * u)).
  { apply Rmult_le_pos; [exact Hcoef | exact Hu]. }
  assert (Hneg : - ((9 / 32) * (u * u)) <= 0).
  { lra. }
  assert (HBpos : 0 <= Btau).
  { apply (Rle_trans 0 (Rabs tau) Btau).
    - apply Rabs_pos.
    - exact Habs. }
  assert (HRabs_pos : 0 <= Rabs tau) by apply Rabs_pos.
  assert (Habs_le1 : Rabs tau * Rabs tau <= Rabs tau * Btau).
  { apply Rmult_le_compat_l; [exact HRabs_pos | exact Habs]. }
  assert (Habs_le2 : Rabs tau * Btau <= Btau * Btau).
  { apply Rmult_le_compat_r; [exact HBpos | exact Habs]. }
  assert (Habs_le : Rabs tau * Rabs tau <= Btau * Btau).
  { eapply Rle_trans; [exact Habs_le1 | exact Habs_le2]. }
  assert (Htau_sq_abs : tau * tau = Rabs tau * Rabs tau).
  { unfold Rabs. destruct (Rcase_abs tau); ring. }
  assert (HsqB : tau * tau <= Btau * Btau).
  { rewrite Htau_sq_abs; exact Habs_le. }
  assert (Hcoef25 : 0 <= 25 / 18).
  { apply Rlt_le. unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat; lra. }
  assert (Hmono : (25 / 18) * (tau * tau) <= (25 / 18) * (Btau * Btau)).
  { apply Rmult_le_compat_l; [exact Hcoef25 | exact HsqB]. }
  assert (Hsum : - ((9 / 32) * (u * u)) + (25 / 18) * (tau * tau)
                  <= (25 / 18) * (tau * tau)).
  { lra. }
  apply (Rle_trans _ ((25 / 18) * (tau * tau)) ((25 / 18) * (Btau * Btau)) Hsum Hmono).
Qed.

Lemma Step09_weighted_bound :
  forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    sumN Q (fun q => wq q * Step09_log_lhs (xi q) (tau q))
      <= (25 / 18) * (Btau * Btau).
Proof.
  intros Q wq xi tau Btau Hw Hwq Htau.
  set (C := (25 / 18) * (Btau * Btau)).
  set (f := fun q : nat => Step09_log_lhs (xi q) (tau q)).
  assert (Hfbound : forall q, (q < Q)%nat -> f q <= C).
  { intros q Hq. unfold f, C.
    apply Step09_canonical_bound.
    exact (Htau q Hq). }
  assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * f q)).
  { apply sumN_nonneg_base.
    intros q Hq.
    specialize (Hwq q Hq).
    specialize (Hfbound q Hq).
    assert (Hc : 0 <= C - f q).
    { apply (Rplus_le_compat_r (- f q)) in Hfbound.
      rewrite Rplus_opp_r in Hfbound.
      exact Hfbound. }
    rewrite <- Rmult_minus_distr_l.
    apply Rmult_le_pos; [exact Hwq | exact Hc]. }
  rewrite sumN_minus in Hdiff.
  rewrite (sumN_scale_r Q C wq) in Hdiff.
  rewrite Hw in Hdiff.
  rewrite Rmult_1_l in Hdiff.
  apply Step09_sub_le.
  exact Hdiff.
Qed.

Lemma Step09_exp_le :
  forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y Hxy.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - apply Rlt_le.
    apply exp_increasing.
    exact Hlt.
  - assert (Heq : x = y) by lra.
    rewrite Heq.
    apply Rle_refl.
Qed.

Theorem v0030_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R)
         (sig_pi sig_mu Btau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (xi0 tau0 : R),
      Step09_gen_exponent sig_pi sig_mu tau0 xi0 =
      Step09_gen_completed sig_pi sig_mu tau0 xi0)
    /\
    (forall (xi0 tau0 : R),
      Step09_log_lhs xi0 tau0 = Step09_log_rhs xi0 tau0)
    /\
    (forall q, (q < Q)%nat ->
      Step09_log_lhs (xi q) (tau q) <= (25 / 18) * (Btau * Btau))
    /\
    (sumN Q (fun q => wq q * Step09_log_lhs (xi q) (tau q))
      <= (25 / 18) * (Btau * Btau))
    /\
    (exp (sumN Q (fun q => wq q * Step09_log_lhs (xi q) (tau q)))
      <= exp ((25 / 18) * (Btau * Btau))).
Proof.
  intros Q wq xi tau sig_pi sig_mu Btau Hw Hwq Hspi Hsm HB Htau.
  repeat match goal with |- _ /\ _ => split end.
  - intros xi0 tau0.
    apply Step09_general_identity; assumption.
  - intros xi0 tau0.
    apply Step09_canonical_identity.
  - intros q Hq.
    apply Step09_canonical_bound.
    exact (Htau q Hq).
  - apply Step09_weighted_bound; assumption.
  - apply Step09_exp_le.
    apply Step09_weighted_bound; assumption.
Qed.
