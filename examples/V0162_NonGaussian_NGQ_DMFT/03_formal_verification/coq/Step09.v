From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_D (sig_pi sig_mu : R) : R :=
  sig_mu ^ 2 - sig_pi ^ 2.

Definition Step09_logrho (sig_pi sig_mu : R) (xi tau : nat -> R) (q : nat) : R :=
  ln (sig_mu / sig_pi) +
    (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)).

Definition Step09_Crho (sig_pi sig_mu Btau : R) : R :=
  (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)).

Theorem v0162_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R)
         (sig_pi sig_mu Btau : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 < Btau ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall q : nat, (q < Q)%nat ->
       Step09_logrho sig_pi sig_mu xi tau q =
       ln (sig_mu / sig_pi) +
         (- ((Step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)) *
             (xi q + (sig_mu / Step09_D sig_pi sig_mu) * tau q) ^ 2) +
          tau q ^ 2 / (2 * Step09_D sig_pi sig_mu)))
    /\ (forall q : nat, (q < Q)%nat ->
       Step09_logrho sig_pi sig_mu xi tau q <=
       ln (sig_mu / sig_pi) +
         Btau ^ 2 / (2 * Step09_D sig_pi sig_mu))
    /\ (forall q : nat, (q < Q)%nat ->
       0 < exp (Step09_logrho sig_pi sig_mu xi tau q) /\
       exp (Step09_logrho sig_pi sig_mu xi tau q) <=
         Step09_Crho sig_pi sig_mu Btau)
    /\ sumN Q (fun q => wq q * exp (Step09_logrho sig_pi sig_mu xi tau q)) <=
         Step09_Crho sig_pi sig_mu Btau
    /\ sumN Q (fun q => wq q * Step09_logrho sig_pi sig_mu xi tau q) <=
         ln (sig_mu / sig_pi) +
         Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)
    /\ (forall x t : R,
         x ^ 2 / 2 - (t + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2) =
         - ((Step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)) *
             (x + (sig_mu / Step09_D sig_pi sig_mu) * t) ^ 2)
         + t ^ 2 / (2 * Step09_D sig_pi sig_mu))
    /\ ((sig_pi = 4 / 5 /\ sig_mu = 1) ->
         forall x t : R,
           x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
           - ((9 / 32) * (x + (25 / 9) * t) ^ 2) + (25 / 18) * t ^ 2).
Proof.
  intros Q wq xi tau sig_pi sig_mu Btau Hspi Hord HB Hsum Hwq Htau_bound.
  assert (Hsmu_pos : 0 < sig_mu) by lra.
  assert (HDpos : 0 < sig_mu ^ 2 - sig_pi ^ 2).
  { replace (sig_mu ^ 2 - sig_pi ^ 2)
      with ((sig_mu - sig_pi) * (sig_mu + sig_pi)) by ring.
    apply Rmult_lt_0_compat; lra. }
  assert (HD_step : 0 < Step09_D sig_pi sig_mu)
    by (unfold Step09_D; exact HDpos).
  assert (Hspi_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hspi).
  assert (Hspi2_pos : 0 < sig_pi ^ 2) by nra.
  assert (Hspi2_nz : sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact Hspi2_pos).
  assert (H2spi2_pos : 0 < 2 * sig_pi ^ 2) by lra.
  assert (H2spi2_nz : 2 * sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact H2spi2_pos).
  assert (HDnz : sig_mu ^ 2 - sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact HDpos).
  assert (HD2_pos : 0 < (sig_mu ^ 2 - sig_pi ^ 2) ^ 2) by nra.
  assert (HD2_nz : (sig_mu ^ 2 - sig_pi ^ 2) ^ 2 <> 0)
    by (apply Rgt_not_eq; exact HD2_pos).
  assert (H2D_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2)) by lra.
  assert (H2D_nz : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0)
    by (apply Rgt_not_eq; exact H2D_pos).
  assert (Hratio_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - exact Hsmu_pos.
    - apply Rinv_0_lt_compat. exact Hspi. }

  assert (Hgen : forall x t : R,
    x ^ 2 / 2 - (t + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2) =
    - ((Step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)) *
        (x + (sig_mu / Step09_D sig_pi sig_mu) * t) ^ 2)
    + t ^ 2 / (2 * Step09_D sig_pi sig_mu)).
  { intros x t. unfold Step09_D in *.
    field; repeat split; try lra;
      try (apply Rgt_not_eq; lra);
      try exact Hspi_nz;
      try exact Hspi2_nz;
      try exact H2spi2_nz;
      try exact HDnz;
      try exact HD2_nz;
      try exact H2D_nz;
      try (apply Rgt_not_eq; nra). }

  assert (Hcanon : forall x t : R,
    x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
    - ((9 / 32) * (x + (25 / 9) * t) ^ 2) + (25 / 18) * t ^ 2).
  { intros x t.
    field; repeat split; try lra; try (apply Rgt_not_eq; lra). }

  assert (Hlog_eq : forall q : nat, (q < Q)%nat ->
    Step09_logrho sig_pi sig_mu xi tau q =
    ln (sig_mu / sig_pi) +
      (- ((Step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)) *
          (xi q + (sig_mu / Step09_D sig_pi sig_mu) * tau q) ^ 2) +
       tau q ^ 2 / (2 * Step09_D sig_pi sig_mu))).
  { intros q Hq.
    unfold Step09_logrho.
    rewrite (Hgen (xi q) (tau q)).
    reflexivity. }

  assert (Hlog_le : forall q : nat, (q < Q)%nat ->
    Step09_logrho sig_pi sig_mu xi tau q <=
    ln (sig_mu / sig_pi) +
      Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)).
  { intros q Hq.
    rewrite (Hlog_eq q Hq).
    apply Rplus_le_compat_l.
    remember (xi q + (sig_mu / Step09_D sig_pi sig_mu) * tau q)
      as u eqn:Hu.
    set (k := Step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)).
    assert (Hkpos : 0 < k).
    { unfold k, Rdiv.
      apply Rmult_lt_0_compat.
      - exact HD_step.
      - apply Rinv_0_lt_compat. nra. }
    assert (HsqU : 0 <= u ^ 2) by nra.
    assert (Hprod : 0 <= k * u ^ 2).
    { apply Rmult_le_pos; [left; exact Hkpos | exact HsqU]. }
    assert (Hneg : - (k * u ^ 2) <= 0).
    { assert (Htmp : 0 + (- (k * u ^ 2)) <= k * u ^ 2 + (- (k * u ^ 2))).
      { apply Rplus_le_compat_r. exact Hprod. }
      rewrite Rplus_0_l, Rplus_opp_r in Htmp.
      exact Htmp. }
    pose proof (Htau_bound q Hq) as Habs.
    assert (Hsq_tau : tau q ^ 2 <= Btau ^ 2).
    { unfold Rabs in Habs; destruct (Rcase_abs (tau q)); nra. }
    assert (Hdivle : tau q ^ 2 / (2 * Step09_D sig_pi sig_mu) <=
                     Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. lra.
      - exact Hsq_tau. }
    assert (Hstep : - (k * u ^ 2) + tau q ^ 2 / (2 * Step09_D sig_pi sig_mu) <=
                     0 + tau q ^ 2 / (2 * Step09_D sig_pi sig_mu)).
    { apply Rplus_le_compat_r. exact Hneg. }
    rewrite Rplus_0_l in Hstep.
    apply Rle_trans with (tau q ^ 2 / (2 * Step09_D sig_pi sig_mu));
      [exact Hstep | exact Hdivle]. }

  assert (H_exp_le : forall x y : R, x <= y -> exp x <= exp y).
  { intros x y Hxy.
    destruct (Rlt_le_dec x y) as [Hlt | Hge].
    - left. apply exp_increasing. exact Hlt.
    - assert (Heq : x = y) by lra.
      rewrite Heq. right. reflexivity. }

  assert (Hexple : forall q : nat, (q < Q)%nat ->
    exp (Step09_logrho sig_pi sig_mu xi tau q) <=
    Step09_Crho sig_pi sig_mu Btau).
  { intros q Hq.
    pose proof (Hlog_le q Hq) as Hle.
    assert (Hexp1 : exp (Step09_logrho sig_pi sig_mu xi tau q) <=
                    exp (ln (sig_mu / sig_pi) +
                         Btau ^ 2 / (2 * Step09_D sig_pi sig_mu))).
    { apply H_exp_le. exact Hle. }
    assert (Hexp_eq :
      exp (ln (sig_mu / sig_pi) +
           Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)) =
      Step09_Crho sig_pi sig_mu Btau).
    { unfold Step09_Crho.
      rewrite exp_plus.
      rewrite (exp_ln (sig_mu / sig_pi) Hratio_pos).
      reflexivity. }
    rewrite Hexp_eq in Hexp1.
    exact Hexp1. }

  assert (Hweighted_le :
    forall (f : nat -> R) (C : R),
      (forall q : nat, (q < Q)%nat -> f q <= C) ->
      sumN Q (fun q => wq q * f q) <= C).
  { intros f C Hf.
    assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hwq q Hq) as Hwqq.
      pose proof (Hf q Hq) as Hfq.
      assert (HCf : 0 <= C - f q) by lra.
      assert (Hmult : 0 <= wq q * (C - f q)).
      { apply Rmult_le_pos; [exact Hwqq | exact HCf]. }
      replace (wq q * C - wq q * f q)
        with (wq q * (C - f q)) by ring.
      exact Hmult. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra. }

  assert (Hlogsum_le :
    sumN Q (fun q => wq q * Step09_logrho sig_pi sig_mu xi tau q) <=
    ln (sig_mu / sig_pi) +
      Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)).
  { apply Hweighted_le with
      (f := fun q : nat => Step09_logrho sig_pi sig_mu xi tau q)
      (C := ln (sig_mu / sig_pi) +
            Btau ^ 2 / (2 * Step09_D sig_pi sig_mu)).
    intros q Hq. exact (Hlog_le q Hq). }

  assert (Hexpsum_le :
    sumN Q (fun q => wq q * exp (Step09_logrho sig_pi sig_mu xi tau q)) <=
    Step09_Crho sig_pi sig_mu Btau).
  { apply Hweighted_le with
      (f := fun q : nat => exp (Step09_logrho sig_pi sig_mu xi tau q))
      (C := Step09_Crho sig_pi sig_mu Btau).
    intros q Hq. exact (Hexple q Hq). }

  repeat match goal with |- _ /\ _ => split end.
  - intros q Hq. exact (Hlog_eq q Hq).
  - intros q Hq. exact (Hlog_le q Hq).
  - intros q Hq. split.
    + apply exp_pos.
    + exact (Hexple q Hq).
  - exact Hexpsum_le.
  - exact Hlogsum_le.
  - exact Hgen.
  - intros Hspecial. exact Hcanon.
Qed.
