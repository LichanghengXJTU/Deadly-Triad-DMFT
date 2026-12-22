From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0058_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (sigpi sigmu t x : R),
        0 < sigpi ->
        sigpi < sigmu ->
        - (((t + sigmu * x) ^ 2) / (2 * sigpi ^ 2)) + (x ^ 2) / 2 =
        - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
             (x + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * t) ^ 2)
        + (t ^ 2) / (2 * (sigmu ^ 2 - sigpi ^ 2)))
    /\
    (forall t x : R,
        - (((t + x) ^ 2) / (2 * (4 / 5) ^ 2)) + (x ^ 2) / 2 =
        - ((9 / 32) * (x + (25 / 9) * t) ^ 2)
        + (25 / 18) * t ^ 2)
    /\
    (forall q : nat, (q < Q)%nat ->
        - (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2)) + (xi q) ^ 2 / 2
        <= (25 / 18) * Btau ^ 2)
    /\
    sumN Q
      (fun q : nat =>
         wq q *
           ((5 / 4) *
              exp (- (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
                   + (xi q) ^ 2 / 2)))
    <= (5 / 4) * exp ((25 / 18) * Btau ^ 2).
Proof.
  intros Q wq tau xi Btau Hw Hwq_nonneg Habs.

  assert (Hgen : forall (sigpi sigmu t x : R),
      0 < sigpi ->
      sigpi < sigmu ->
      - (((t + sigmu * x) ^ 2) / (2 * sigpi ^ 2)) + (x ^ 2) / 2 =
      - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
           (x + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * t) ^ 2)
      + (t ^ 2) / (2 * (sigmu ^ 2 - sigpi ^ 2))).
  {
    intros sigpi sigmu t x Hsigpi Hsigmu.
    assert (H2_nz : 2 <> 0) by lra.
    assert (Hsigpi_nz : sigpi <> 0) by lra.
    assert (Hsigmu_nz : sigmu <> 0) by lra.
    assert (Hdiff_nz : sigmu - sigpi <> 0) by lra.
    assert (Hsum_nz : sigmu + sigpi <> 0) by lra.
    assert (Hsigpi2_pos : 0 < sigpi ^ 2) by nra.
    assert (Hsigpi2_nz : sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsigpi2_pos).
    assert (Hdiff_pos : 0 < sigmu - sigpi) by lra.
    assert (Hsum_pos : 0 < sigmu + sigpi) by lra.
    assert (Hdelta_pos : 0 < sigmu ^ 2 - sigpi ^ 2).
    { replace (sigmu ^ 2 - sigpi ^ 2) with ((sigmu - sigpi) * (sigmu + sigpi)) by ring.
      apply Rmult_lt_0_compat; [exact Hdiff_pos | exact Hsum_pos]. }
    assert (Hdelta_nz : sigmu ^ 2 - sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hdelta_pos).
    assert (Hprod1_pos : 0 < 2 * sigpi ^ 2).
    { apply Rmult_lt_0_compat; [lra | exact Hsigpi2_pos]. }
    assert (Hprod1_nz : 2 * sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hprod1_pos).
    assert (Hprod2_pos : 0 < 2 * (sigmu ^ 2 - sigpi ^ 2)).
    { apply Rmult_lt_0_compat; [lra | exact Hdelta_pos]. }
    assert (Hprod2_nz : 2 * (sigmu ^ 2 - sigpi ^ 2) <> 0) by (apply Rgt_not_eq; exact Hprod2_pos).
    field; repeat split; assumption.
  }

  assert (Hcan : forall t x : R,
      - (((t + x) ^ 2) / (2 * (4 / 5) ^ 2)) + (x ^ 2) / 2 =
      - ((9 / 32) * (x + (25 / 9) * t) ^ 2)
      + (25 / 18) * t ^ 2).
  {
    intros t x.
    assert (H2_nz : 2 <> 0) by lra.
    assert (H9_nz : 9 <> 0) by lra.
    assert (H32_nz : 32 <> 0) by lra.
    assert (H18_nz : 18 <> 0) by lra.
    assert (H45_pos : 0 < 4 / 5) by lra.
    assert (H45_nz : 4 / 5 <> 0) by lra.
    assert (H45sq_pos : 0 < (4 / 5) ^ 2).
    { replace ((4 / 5) ^ 2) with ((4 / 5) * (4 / 5)) by ring.
      apply Rmult_lt_0_compat; [exact H45_pos | exact H45_pos]. }
    assert (H45sq_nz : (4 / 5) ^ 2 <> 0) by (apply Rgt_not_eq; exact H45sq_pos).
    assert (H2_pos : 0 < 2) by lra.
    assert (Hprod_pos : 0 < 2 * (4 / 5) ^ 2).
    { apply Rmult_lt_0_compat; [exact H2_pos | exact H45sq_pos]. }
    assert (Hprod_nz : 2 * (4 / 5) ^ 2 <> 0) by (apply Rgt_not_eq; exact Hprod_pos).
    field; repeat split; assumption.
  }

  assert (Hpoint : forall q : nat, (q < Q)%nat ->
      - (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2)) + (xi q) ^ 2 / 2
      <= (25 / 18) * Btau ^ 2).
  {
    intros q Hq.
    assert (Habsq := Habs q Hq).
    assert (Hsq : (tau q) ^ 2 <= Btau ^ 2).
    { unfold Rabs in Habsq. destruct (Rcase_abs (tau q)); nra. }
    rewrite (Hcan (tau q) (xi q)).
    set (u := xi q + (25 / 9) * tau q).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hcoef_nonneg : 0 <= 9 / 32) by lra.
    assert (Hprod_nonneg : 0 <= (9 / 32) * u ^ 2).
    { apply Rmult_le_pos; [exact Hcoef_nonneg | exact Hu2]. }
    assert (Hneg : - ((9 / 32) * u ^ 2) <= 0) by lra.
    assert (Hcoef2_nonneg : 0 <= 25 / 18) by lra.
    assert (Hmult : (25 / 18) * (tau q) ^ 2 <= (25 / 18) * Btau ^ 2).
    { apply Rmult_le_compat_l; [exact Hcoef2_nonneg | exact Hsq]. }
    assert (Hfinal1 : - ((9 / 32) * u ^ 2) + (25 / 18) * (tau q) ^ 2
                      <= 0 + (25 / 18) * (tau q) ^ 2).
    { apply Rplus_le_compat_r; exact Hneg. }
    rewrite Rplus_0_l in Hfinal1.
    exact (Rle_trans _ _ _ Hfinal1 Hmult).
  }

  assert (Hexp_point : forall q : nat, (q < Q)%nat ->
      (5 / 4) * exp
        (- (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
         + (xi q) ^ 2 / 2)
      <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
  {
    intros q Hq.
    apply Rmult_le_compat_l.
    - lra.
    - destruct (Rlt_le_dec
          (- (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
           + (xi q) ^ 2 / 2)
          ((25 / 18) * Btau ^ 2)) as [Hlt | Hge].
      * left. apply exp_increasing. exact Hlt.
      * assert (Hle := Hpoint q Hq).
        assert (Heq :
          - (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
          + (xi q) ^ 2 / 2 = (25 / 18) * Btau ^ 2).
        { apply Rle_antisym; [exact Hle | exact Hge]. }
        rewrite Heq.
        right.
        reflexivity.
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hgen.
  - exact Hcan.
  - exact Hpoint.
  - assert (Hdiff_sum : 0 <= sumN Q
        (fun q : nat =>
           wq q * ((5 / 4) * exp ((25 / 18) * Btau ^ 2)) -
           wq q * ((5 / 4) * exp
             (- (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
              + (xi q) ^ 2 / 2)))).
    {
      apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hwq_nonneg; exact Hq).
      assert (Hep := Hexp_point q Hq).
      assert (Hprod_le :
        wq q * ((5 / 4) * exp
          (- (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
           + (xi q) ^ 2 / 2))
        <= wq q * ((5 / 4) * exp ((25 / 18) * Btau ^ 2))).
      { apply Rmult_le_compat_l; [exact Hwq | exact Hep]. }
      lra.
    }
    rewrite sumN_minus in Hdiff_sum.
    rewrite (sumN_scale_r Q ((5 / 4) * exp ((25 / 18) * Btau ^ 2)) wq) in Hdiff_sum.
    rewrite Hw in Hdiff_sum.
    rewrite Rmult_1_l in Hdiff_sum.
    lra.
Qed.
