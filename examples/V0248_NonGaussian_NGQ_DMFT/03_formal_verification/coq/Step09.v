From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0248_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (f : nat -> R)
         (xi tau sig_pi sig_mu Btau C : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    - Btau <= tau ->
    tau <= Btau ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> f q <= C) ->
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
       = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2)
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
 /\ (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
       = - ((9 / 32) * (xi + 25 * tau / 9) ^ 2) + 25 * tau ^ 2 / 18)
 /\ (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
       <= Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
 /\ (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
       <= 25 * Btau ^ 2 / 18)
 /\ (exp (ln (5 / 4) + (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2))
       <= (5 / 4) * exp (25 * Btau ^ 2 / 18))
 /\ (sumN Q (fun q : nat => wq q * f q) <= C).
Proof.
  intros Q wq f xi tau sig_pi sig_mu Btau C
         Hsigpi Hsigmu HB HtauL HtauU Hw Hwn Hf.

  assert (HD : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Htau_sq : tau ^ 2 <= Btau ^ 2) by nra.

  assert (Hgen :
    xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { field; repeat split; try lra; try nra. }

  assert (Hcan :
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      = - ((9 / 32) * (xi + 25 * tau / 9) ^ 2) + 25 * tau ^ 2 / 18).
  { field; repeat split; try lra; try nra. }

  assert (Hgen_bound :
    xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      <= Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  {
    assert (Hdiv_le :
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        <= Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. nra.
      - exact Htau_sq. }
    assert (Hneg :
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) <= 0).
    { remember (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) as u eqn:Hu.
      assert (Hratio_nonneg :
        0 <= (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
      { left. unfold Rdiv. apply Rmult_lt_0_compat.
        - exact HD.
        - apply Rinv_0_lt_compat. nra. }
      assert (Hu2 : 0 <= u ^ 2) by nra.
      assert (Hprod :
        0 <= ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) * u ^ 2)
        by (apply Rmult_le_pos; assumption).
      lra. }
    rewrite Hgen.
    lra.
  }

  assert (Hcan_bound :
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 <= 25 * Btau ^ 2 / 18).
  {
    assert (Hc_bound :
      25 * tau ^ 2 / 18 <= 25 * Btau ^ 2 / 18).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. lra.
      - apply Rmult_le_compat_l; [lra | exact Htau_sq]. }
    assert (Hneg : - ((9 / 32) * (xi + 25 * tau / 9) ^ 2) <= 0).
    { remember (xi + 25 * tau / 9) as u eqn:Hu.
      assert (Hu2 : 0 <= u ^ 2) by nra.
      assert (Hprod : 0 <= (9 / 32) * u ^ 2)
        by (apply Rmult_le_pos; [lra | exact Hu2]).
      lra. }
    rewrite Hcan.
    lra.
  }

  assert (Hexp_bound :
    exp (ln (5 / 4) + (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2))
      <= (5 / 4) * exp (25 * Btau ^ 2 / 18)).
  {
    assert (Hexp_le :
      exp (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2)
        <= exp (25 * Btau ^ 2 / 18)).
    { destruct (Rlt_le_dec
          (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2)
          (25 * Btau ^ 2 / 18)) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq :
          xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
            = 25 * Btau ^ 2 / 18) by lra.
        rewrite Heq. right. reflexivity. }
    rewrite exp_plus.
    replace (exp (ln (5 / 4))) with (5 / 4)
      by (symmetry; apply exp_ln; lra).
    apply Rmult_le_compat_l; [lra | exact Hexp_le].
  }

  assert (Hweighted : sumN Q (fun q : nat => wq q * f q) <= C).
  {
    assert (Hdiff :
      0 <= sumN Q (fun q : nat => wq q * C - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq : 0 <= wq q) by exact (Hwn q Hq).
      assert (Hfq : f q <= C) by exact (Hf q Hq).
      assert (Hsub : 0 <= C - f q) by lra.
      replace (wq q * C - wq q * f q) with (wq q * (C - f q)) by ring.
      apply Rmult_le_pos; assumption. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw in Hdiff.
    lra.
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hgen.
  - exact Hcan.
  - exact Hgen_bound.
  - exact Hcan_bound.
  - exact Hexp_bound.
  - exact Hweighted.
Qed.
