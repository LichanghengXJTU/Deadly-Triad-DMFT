From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_delta (sig_pi sig_mu : R) : R :=
  sig_mu ^ 2 - sig_pi ^ 2.

Definition Step09_rho_bound (Btau : R) : R :=
  (5 / 4) * exp ((25 / 18) * Btau ^ 2).

Lemma Step09_exp_mono_le : forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y Hxy.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - left. apply exp_increasing. exact Hlt.
  - assert (Heq : x = y) by lra.
    rewrite Heq. right. reflexivity.
Qed.

Lemma Step09_particle_exp_bound :
  forall (tau Btau : R),
    Rabs tau <= Btau ->
    (5 / 4) * exp ((25 / 18) * tau ^ 2) <= Step09_rho_bound Btau.
Proof.
  intros tau Btau Habs.
  assert (Hsq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau); nra. }
  assert (Hcpos : 0 < 25 / 18).
  { unfold Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]. }
  assert (Hmul : (25 / 18) * tau ^ 2 <= (25 / 18) * Btau ^ 2).
  { apply Rmult_le_compat_l; [left; exact Hcpos | exact Hsq]. }
  assert (Hexp : exp ((25 / 18) * tau ^ 2) <= exp ((25 / 18) * Btau ^ 2)).
  { apply Step09_exp_mono_le. exact Hmul. }
  assert (H54 : 0 < 5 / 4).
  { unfold Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]. }
  unfold Step09_rho_bound.
  apply Rmult_le_compat_l; [left; exact H54 | exact Hexp].
Qed.

Lemma Step09_weighted_bound :
  forall (Q : nat) (wq f : nat -> R) (C : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> f q <= C) ->
    sumN Q (fun q : nat => wq q * f q) <= C.
Proof.
  intros Q wq f C Hsum Hnn Hf.
  assert (Hdiff : 0 <= sumN Q (fun q : nat => wq q * C - wq q * f q)).
  { apply sumN_nonneg_base.
    intros q Hq.
    assert (Hfq : f q <= C) by (apply Hf; exact Hq).
    assert (H0 : 0 <= C - f q) by lra.
    assert (Hprod : 0 <= wq q * (C - f q)).
    { apply Rmult_le_pos; [apply Hnn; exact Hq | exact H0]. }
    replace (wq q * C - wq q * f q) with (wq q * (C - f q)) by ring.
    exact Hprod. }
  rewrite sumN_minus in Hdiff.
  rewrite sumN_scale_r in Hdiff.
  rewrite Hsum in Hdiff.
  lra.
Qed.

Theorem v0034_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_q : nat -> R)
         (sig_pi sig_mu tau xi Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_q q) <= Btau) ->
    ( (- (((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)))
      + xi ^ 2 / 2 =
      - ((Step09_delta sig_pi sig_mu / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / Step09_delta sig_pi sig_mu) * tau) ^ 2)
      + tau ^ 2 / (2 * Step09_delta sig_pi sig_mu) )
    /\ ( (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
         - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
         + (25 / 18) * tau ^ 2 )
    /\ (forall q : nat, (q < Q)%nat ->
          (5 / 4) * exp ((25 / 18) * (tau_q q) ^ 2)
          <= Step09_rho_bound Btau)
    /\ (sumN Q (fun q : nat =>
          wq q * ((5 / 4) * exp ((25 / 18) * (tau_q q) ^ 2)))
        <= Step09_rho_bound Btau).
Proof.
  intros Q wq tau_q sig_pi sig_mu tau xi Btau Hsum Hnn Hspi Hlt HB.
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hdel_eq : sig_mu ^ 2 - sig_pi ^ 2 =
                       (sig_mu - sig_pi) * (sig_mu + sig_pi)) by ring.
    assert (Hdel_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2).
    { rewrite Hdel_eq. apply Rmult_lt_0_compat; lra. }
    assert (Hspi2_pos : 0 < sig_pi ^ 2) by nra.
    assert (Hspi2_nz : sig_pi ^ 2 <> 0).
    { intro Heq. rewrite Heq in Hspi2_pos. lra. }
    assert (Hdel_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0).
    { intro Heq. rewrite Heq in Hdel_pos. lra. }
    assert (H2spi2_pos : 0 < 2 * sig_pi ^ 2).
    { apply Rmult_lt_0_compat; [lra | exact Hspi2_pos]. }
    assert (H2spi2_nz : 2 * sig_pi ^ 2 <> 0).
    { intro Heq. rewrite Heq in H2spi2_pos. lra. }
    assert (H2del_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2)).
    { apply Rmult_lt_0_compat; [lra | exact Hdel_pos]. }
    assert (H2del_nz : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0).
    { intro Heq. rewrite Heq in H2del_pos. lra. }
    unfold Step09_delta.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - intros q Hq.
    exact (Step09_particle_exp_bound (tau_q q) Btau (HB q Hq)).
  - apply (Step09_weighted_bound Q wq
      (fun q : nat => (5 / 4) * exp ((25 / 18) * (tau_q q) ^ 2))
      (Step09_rho_bound Btau)).
    + exact Hsum.
    + exact Hnn.
    + intros q Hq.
      exact (Step09_particle_exp_bound (tau_q q) Btau (HB q Hq)).
Qed.
