From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0020_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_v xi_v : nat -> R)
         (sig_pi sig_mu Btau D xi tau : R),
    sig_pi > 0 ->
    sig_pi < sig_mu ->
    Btau >= 0 ->
    D = sig_mu ^ 2 - sig_pi ^ 2 ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_v q) <= Btau) ->
    Rabs tau <= Btau ->
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
       = - (D / (2 * sig_pi ^ 2)) *
             (xi + (sig_mu / D) * tau) ^ 2
           + tau ^ 2 / (2 * D))
    /\
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
       = - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
           + (25 / 18) * tau ^ 2)
    /\
    (ln (sig_mu / sig_pi) -
       D / (2 * sig_pi ^ 2) *
         (xi + (sig_mu / D) * tau) ^ 2
       + tau ^ 2 / (2 * D)
       <= ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * D))
    /\
    (exp (ln (sig_mu / sig_pi) -
          D / (2 * sig_pi ^ 2) *
            (xi + (sig_mu / D) * tau) ^ 2
          + tau ^ 2 / (2 * D))
       <= (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * D)))
    /\
    (sumN Q (fun q : nat =>
       wq q *
       exp (ln (sig_mu / sig_pi) -
            D / (2 * sig_pi ^ 2) *
              (xi_v q + (sig_mu / D) * tau_v q) ^ 2
            + tau_v q ^ 2 / (2 * D)))
       <= (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * D))).
Proof.
  intros Q wq tau_v xi_v sig_pi sig_mu Btau D xi tau
         Hsigpi Hlt HB HD Hw Hwq Htauq Htau0.
  assert (Hsigmu : 0 < sig_mu) by lra.
  assert (HDpos : 0 < D).
  { rewrite HD. nra. }
  assert (Hratio_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - exact Hsigmu.
    - apply Rinv_0_lt_compat. exact Hsigpi. }
  assert (Hlog_any :
    forall x t : R, Rabs t <= Btau ->
      ln (sig_mu / sig_pi) -
        D / (2 * sig_pi ^ 2) *
          (x + (sig_mu / D) * t) ^ 2
        + t ^ 2 / (2 * D)
        <= ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * D)).
  { intros x t Ht.
    set (u := x + (sig_mu / D) * t).
    assert (Hsq : t ^ 2 <= Btau ^ 2).
    { unfold Rabs in Ht; destruct (Rcase_abs t); nra. }
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (HApos : 0 <= D / (2 * sig_pi ^ 2)).
    { unfold Rdiv. left. apply Rmult_lt_0_compat.
      - exact HDpos.
      - apply Rinv_0_lt_compat. nra. }
    assert (Hneg : 0 <= (D / (2 * sig_pi ^ 2)) * u ^ 2)
      by (apply Rmult_le_pos; assumption).
    assert (Hdiv : t ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. nra.
      - exact Hsq. }
    assert (Hle1 : - (D / (2 * sig_pi ^ 2)) * u ^ 2 + t ^ 2 / (2 * D)
                     <= t ^ 2 / (2 * D)).
    { lra. }
    assert (Hle2 : t ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)).
    { exact Hdiv. }
    lra. }
  assert (Hexp_any :
    forall x t : R, Rabs t <= Btau ->
      exp (ln (sig_mu / sig_pi) -
           D / (2 * sig_pi ^ 2) *
             (x + (sig_mu / D) * t) ^ 2
           + t ^ 2 / (2 * D))
      <= (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * D))).
  { intros x t Ht.
    set (L := ln (sig_mu / sig_pi) -
               D / (2 * sig_pi ^ 2) *
                 (x + (sig_mu / D) * t) ^ 2
               + t ^ 2 / (2 * D)).
    set (Rlog := ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * D)).
    assert (HLle : L <= Rlog).
    { unfold L, Rlog. apply Hlog_any. exact Ht. }
    destruct (Rlt_le_dec L Rlog) as [HltLR | HgeLR].
    - apply Rle_trans with (exp Rlog).
      + left. apply exp_increasing. exact HltLR.
      + unfold Rlog. rewrite exp_plus.
        assert (Hexp_ratio :
          exp (ln (sig_mu / sig_pi)) = sig_mu / sig_pi).
        { apply exp_ln. exact Hratio_pos. }
        rewrite Hexp_ratio. apply Rle_refl.
    - assert (Heq : L = Rlog) by lra.
      rewrite Heq. unfold Rlog. rewrite exp_plus.
      assert (Hexp_ratio :
        exp (ln (sig_mu / sig_pi)) = sig_mu / sig_pi).
      { apply exp_ln. exact Hratio_pos. }
      rewrite Hexp_ratio. apply Rle_refl. }
  repeat match goal with |- _ /\ _ => split end.
  - rewrite HD.
    field; repeat split; try lra; try nra.
  - field; repeat split; try lra.
  - apply Hlog_any. exact Htau0.
  - apply Hexp_any. exact Htau0.
  - set (C := (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * D))).
    assert (Hfbound : forall q : nat, (q < Q)%nat ->
      exp (ln (sig_mu / sig_pi) -
           D / (2 * sig_pi ^ 2) *
             (xi_v q + (sig_mu / D) * tau_v q) ^ 2
           + tau_v q ^ 2 / (2 * D)) <= C).
    { intros q Hq. unfold C. apply Hexp_any. exact (Htauq q Hq). }
    assert (Hdiffq : forall q : nat, (q < Q)%nat ->
      0 <= wq q * C - wq q *
        exp (ln (sig_mu / sig_pi) -
             D / (2 * sig_pi ^ 2) *
               (xi_v q + (sig_mu / D) * tau_v q) ^ 2
             + tau_v q ^ 2 / (2 * D))).
    { intros q Hq.
      specialize (Hwq q Hq).
      specialize (Hfbound q Hq).
      assert (Hnonneg : 0 <= wq q) by exact Hwq.
      assert (Hdif : 0 <= C -
        exp (ln (sig_mu / sig_pi) -
             D / (2 * sig_pi ^ 2) *
               (xi_v q + (sig_mu / D) * tau_v q) ^ 2
             + tau_v q ^ 2 / (2 * D))) by lra.
      assert (Hprod : 0 <= wq q * (C -
        exp (ln (sig_mu / sig_pi) -
             D / (2 * sig_pi ^ 2) *
               (xi_v q + (sig_mu / D) * tau_v q) ^ 2
             + tau_v q ^ 2 / (2 * D)))).
      { apply Rmult_le_pos; assumption. }
      rewrite Rmult_minus_distr_l in Hprod.
      exact Hprod. }
    assert (Hdiff : 0 <= sumN Q (fun q : nat =>
        wq q * C - wq q *
        exp (ln (sig_mu / sig_pi) -
             D / (2 * sig_pi ^ 2) *
               (xi_v q + (sig_mu / D) * tau_v q) ^ 2
             + tau_v q ^ 2 / (2 * D)))).
    { apply sumN_nonneg_base. exact Hdiffq. }
    rewrite sumN_minus, sumN_scale_r, Hw in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
