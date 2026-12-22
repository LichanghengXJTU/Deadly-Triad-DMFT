From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0065_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall q, (q < Q)%nat ->
      (1 / 2) * (xi q) ^ 2 - (25 / 32) * ((xi q) + (tau q)) ^ 2 =
      - (9 / 32) * ((xi q) + (25 / 9) * (tau q)) ^ 2
        + (25 / 18) * (tau q) ^ 2)
    /\ sumN Q (fun q =>
         wq q * ((1 / 2) * (xi q) ^ 2 - (25 / 32) * ((xi q) + (tau q)) ^ 2))
       = sumN Q (fun q =>
         wq q * (- (9 / 32) * ((xi q) + (25 / 9) * (tau q)) ^ 2
                 + (25 / 18) * (tau q) ^ 2))
    /\ 0 <= sumN Q (fun q =>
         wq q * ((5 / 4) * exp ((tau q) ^ 2 / (2 * (9 / 25)))))
    /\ sumN Q (fun q =>
         wq q * ((5 / 4) * exp ((tau q) ^ 2 / (2 * (9 / 25)))))
       <= (5 / 4) * exp (Btau ^ 2 / (2 * (9 / 25))).
Proof.
  intros Q wq xi tau Btau Hw_nonneg Hsum HB_nonneg Hbound.
  assert (Hident : forall q, (q < Q)%nat ->
      (1 / 2) * (xi q) ^ 2 - (25 / 32) * ((xi q) + (tau q)) ^ 2 =
      - (9 / 32) * ((xi q) + (25 / 9) * (tau q)) ^ 2
        + (25 / 18) * (tau q) ^ 2).
  { intros q Hq.
    field; repeat split; try lra; try nra. }
  assert (H54_pos : 0 < 5 / 4).
  { unfold Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]. }
  assert (H925_pos : 0 < 9 / 25).
  { unfold Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]. }
  assert (Hden_pos : 0 < 2 * (9 / 25)).
  { apply Rmult_lt_0_compat; [lra | exact H925_pos]. }
  assert (Hrho_le : forall q, (q < Q)%nat ->
      (5 / 4) * exp ((tau q) ^ 2 / (2 * (9 / 25)))
      <= (5 / 4) * exp (Btau ^ 2 / (2 * (9 / 25)))).
  { intros q Hq.
    specialize (Hbound q Hq).
    assert (Hsq : (tau q) ^ 2 <= Btau ^ 2).
    { unfold Rabs in Hbound.
      destruct (Rcase_abs (tau q)); nra. }
    assert (Hdivle :
      (tau q) ^ 2 / (2 * (9 / 25)) <= Btau ^ 2 / (2 * (9 / 25))).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. exact Hden_pos.
      - exact Hsq. }
    assert (Hexp_le :
      exp ((tau q) ^ 2 / (2 * (9 / 25)))
      <= exp (Btau ^ 2 / (2 * (9 / 25)))).
    { destruct (Rlt_le_dec ((tau q) ^ 2 / (2 * (9 / 25))) (Btau ^ 2 / (2 * (9 / 25)))) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq :
          (tau q) ^ 2 / (2 * (9 / 25)) = Btau ^ 2 / (2 * (9 / 25)))
          by (apply Rle_antisym; [exact Hdivle | exact Hge]).
        rewrite Heq. right. reflexivity. }
    apply Rmult_le_compat_l.
    - left. exact H54_pos.
    - exact Hexp_le. }
  repeat match goal with |- _ /\ _ => split end.
  - intros q Hq. exact (Hident q Hq).
  - apply sumN_ext. intros q Hq.
    rewrite (Hident q Hq). reflexivity.
  - apply sumN_nonneg_base. intros q Hq.
    specialize (Hw_nonneg q Hq).
    assert (Hexp_pos : 0 < exp ((tau q) ^ 2 / (2 * (9 / 25)))) by apply exp_pos.
    apply Rmult_le_pos.
    + exact Hw_nonneg.
    + apply Rmult_le_pos.
      * left. exact H54_pos.
      * left. exact Hexp_pos.
  - assert (Hdiff :
      0 <= sumN Q (fun q =>
        wq q * ((5 / 4) * exp (Btau ^ 2 / (2 * (9 / 25))))
        - wq q * ((5 / 4) * exp ((tau q) ^ 2 / (2 * (9 / 25)))))).
    { apply sumN_nonneg_base. intros q Hq.
      specialize (Hw_nonneg q Hq).
      assert (Hmul :
        wq q * ((5 / 4) * exp ((tau q) ^ 2 / (2 * (9 / 25))))
        <= wq q * ((5 / 4) * exp (Btau ^ 2 / (2 * (9 / 25))))).
      { apply Rmult_le_compat_l; [exact Hw_nonneg | apply Hrho_le; exact Hq]. }
      lra. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
Qed.
