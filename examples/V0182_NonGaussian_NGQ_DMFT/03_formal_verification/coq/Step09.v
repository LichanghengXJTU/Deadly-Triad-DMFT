From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0182_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R)
         (sig_mu sig_pi tau xi Btau : R)
         (rho : nat -> R)
         (tau_seq xi_seq : nat -> R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sig_pi > 0 ->
    sig_mu > sig_pi ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_seq q) <= Btau) ->
    (forall q : nat, (q < Q)%nat ->
       ln (rho q) =
         ln (sig_mu / sig_pi) -
           ((tau_seq q + sig_mu * xi_seq q) ^ 2) / (2 * sig_pi ^ 2)
         + xi_seq q ^ 2 / 2) ->
    (forall q : nat, (q < Q)%nat -> 0 < rho q) ->
    (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
     - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
       + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\ (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 =
        - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
          + (25 / 18) * tau ^ 2)
    /\ (forall q : nat, (q < Q)%nat ->
          ln (rho q) <= ln (sig_mu / sig_pi) +
            Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\ (forall q : nat, (q < Q)%nat ->
          rho q <= (sig_mu / sig_pi) *
            exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
    /\ (sumN Q (fun q : nat => wq q * rho q) <=
        (sig_mu / sig_pi) *
          exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
Proof.
  intros Q wq sig_mu sig_pi tau xi Btau rho tau_seq xi_seq
         Hw Hw_nonneg Hpi_pos Hmu_gt HBtau_nonneg Htau_bound Hln Hrho_pos.

  assert (Htwo_nz : 2 <> 0) by lra.
  assert (Hsig_mu_pos : sig_mu > 0) by lra.
  assert (Hpi_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hpi_pos).
  assert (Hpi_sq_nz : sig_pi ^ 2 <> 0) by nra.
  assert (HA_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (HA_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact HA_pos).
  assert (Hdenpi_pos : 0 < 2 * sig_pi ^ 2) by nra.
  assert (Hdenpi_nz : 2 * sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hdenpi_pos).
  assert (HdenA_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2)) by nra.
  assert (HdenA_nz : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0) by (apply Rgt_not_eq; exact HdenA_pos).
  assert (Hbase_pos : 0 < sig_mu / sig_pi) by
    (unfold Rdiv; apply Rmult_lt_0_compat;
      [exact Hsig_mu_pos | apply Rinv_0_lt_compat; exact Hpi_pos]).

  assert (Hcomp_gen : forall tau0 xi0 : R,
    - ((tau0 + sig_mu * xi0) ^ 2) / (2 * sig_pi ^ 2) + xi0 ^ 2 / 2 =
    - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
        (xi0 + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau0) ^ 2
      + tau0 ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  {
    intros tau0 xi0.
    field; repeat split; try assumption; try lra; try nra.
  }

  assert (Hcanon :
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 =
    - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2).
  {
    field; repeat split; try lra; try nra.
  }

  assert (Hlog_bound_all : forall q : nat, (q < Q)%nat ->
    ln (rho q) <= ln (sig_mu / sig_pi) +
      Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  {
    intros q Hq.
    rewrite (Hln q Hq).
    assert (Hfull_square :
      ln (sig_mu / sig_pi) -
        ((tau_seq q + sig_mu * xi_seq q) ^ 2) / (2 * sig_pi ^ 2)
        + xi_seq q ^ 2 / 2 =
      ln (sig_mu / sig_pi) +
        (- ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi_seq q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau_seq q) ^ 2
         + (tau_seq q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    {
      field; repeat split; try assumption; try lra; try nra.
    }
    rewrite Hfull_square.
    set (lnb := ln (sig_mu / sig_pi)).
    set (u := xi_seq q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau_seq q).
    set (coef := (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
    set (d := 2 * (sig_mu ^ 2 - sig_pi ^ 2)).
    assert (Hcoef_pos : 0 < coef) by
      (unfold coef; unfold Rdiv;
       apply Rmult_lt_0_compat;
       [exact HA_pos | apply Rinv_0_lt_compat; exact Hdenpi_pos]).
    assert (Hcoef_nonneg : 0 <= coef) by lra.
    assert (Hu2_nonneg : 0 <= u ^ 2) by nra.
    assert (Hcu_nonneg : 0 <= coef * u ^ 2) by
      (apply Rmult_le_pos; [exact Hcoef_nonneg | exact Hu2_nonneg]).
    assert (Hneg : - coef * u ^ 2 <= 0) by nra.
    pose proof (Htau_bound q Hq) as Habs.
    assert (Hsq : tau_seq q ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Habs; destruct (Rcase_abs (tau_seq q)); nra).
    assert (Hd_pos : 0 < d) by (unfold d; exact HdenA_pos).
    assert (Htau_div : tau_seq q ^ 2 / d <= Btau ^ 2 / d) by
      (unfold Rdiv; apply Rmult_le_compat_r;
       [left; apply Rinv_0_lt_compat; exact Hd_pos | exact Hsq]).
    assert (Hsum_le_pre : - coef * u ^ 2 + tau_seq q ^ 2 / d <= 0 + Btau ^ 2 / d) by
      (apply Rplus_le_compat; [exact Hneg | exact Htau_div]).
    rewrite Rplus_0_l in Hsum_le_pre.
    apply Rplus_le_compat_l.
    exact Hsum_le_pre.
  }

  assert (Hrho_bound_all : forall q : nat, (q < Q)%nat ->
    rho q <= (sig_mu / sig_pi) *
      exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
  {
    intros q Hq.
    pose proof (Hlog_bound_all q Hq) as Hle.
    assert (Hexp_le : exp (ln (rho q)) <=
        exp (ln (sig_mu / sig_pi) +
             Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
      by
      (destruct (Rlt_le_dec (ln (rho q))
              (ln (sig_mu / sig_pi) +
               Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
          as [Hlt | Hge];
        [left; apply exp_increasing; exact Hlt |
         assert (Heq : ln (rho q) =
               ln (sig_mu / sig_pi) +
               Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
           by (apply Rle_antisym; [exact Hle | exact Hge]);
         rewrite Heq; right; reflexivity]).
    rewrite (exp_ln (rho q) (Hrho_pos q Hq)) in Hexp_le.
    rewrite exp_plus in Hexp_le.
    rewrite (exp_ln (sig_mu / sig_pi) Hbase_pos) in Hexp_le.
    exact Hexp_le.
  }

  assert (Hsum_bound :
    sumN Q (fun q : nat => wq q * rho q) <=
      (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
  {
    assert (Hdiff : 0 <= sumN Q (fun q : nat =>
      wq q * ((sig_mu / sig_pi) *
              exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
      - wq q * rho q)).
    {
      apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hw_nonneg; exact Hq).
      assert (HrhoC : rho q <= (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
        by (apply Hrho_bound_all; exact Hq).
      assert (Hqr : 0 <= (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) - rho q)
        by lra.
      assert (Hprod : 0 <= wq q *
        (((sig_mu / sig_pi) *
          exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
         - rho q))
        by (apply Rmult_le_pos; [exact Hwq | exact Hqr]).
      nra.
    }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact (Hcomp_gen tau xi).
  - exact Hcanon.
  - exact Hlog_bound_all.
  - exact Hrho_bound_all.
  - exact Hsum_bound.
Qed.
