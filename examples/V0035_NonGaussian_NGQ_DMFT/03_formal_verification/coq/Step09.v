From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0035_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R) (Btau sigmu sigpi : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    0 <= Btau ->
    0 < sigpi ->
    sigpi < sigmu ->
    (forall tau0 xi0 : R,
       - ((tau0 + sigmu * xi0) ^ 2) / (2 * sigpi ^ 2) + (xi0 ^ 2) / 2
       =
       - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
            (xi0 + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau0) ^ 2)
       + (tau0 ^ 2) / (2 * (sigmu ^ 2 - sigpi ^ 2))) /\
    (forall tau0 xi0 : R,
       (1 / 2) * xi0 ^ 2 - (25 / 32) * (xi0 + tau0) ^ 2
       =
       - ((9 / 32) * (xi0 + (25 / 9) * tau0) ^ 2)
       + (25 / 18) * tau0 ^ 2) /\
    (sumN Q (fun q => wq q *
         ((1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2))
     <= (25 / 18) * Btau ^ 2).
Proof.
  intros Q wq xi tau Btau sigmu sigpi Hw_sum Hw_nonneg Htau HB
         Hsigpi_pos Hsigmu_gt_sigpi.
  assert (Hcan : forall tau0 xi0 : R,
       (1 / 2) * xi0 ^ 2 - (25 / 32) * (xi0 + tau0) ^ 2
       =
       - ((9 / 32) * (xi0 + (25 / 9) * tau0) ^ 2)
       + (25 / 18) * tau0 ^ 2).
  { intros tau0 xi0. field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra). }
  repeat match goal with |- _ /\ _ => split end.
  - intros tau0 xi0.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
  - intros tau0 xi0.
    apply Hcan.
  - set (rhs := (25 / 18) * Btau ^ 2).
    assert (Hcoef9 : 0 <= 9 / 32).
    { unfold Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le; apply Rinv_0_lt_compat; lra]. }
    assert (Hcoef25 : 0 <= 25 / 18).
    { unfold Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le; apply Rinv_0_lt_compat; lra]. }
    assert (HfC : forall q, (q < Q)%nat ->
        (1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2 <= rhs).
    { intros q Hq.
      specialize (Htau q Hq).
      rewrite (Hcan (tau q) (xi q)).
      set (Aq := 9 / 32 * (xi q + 25 / 9 * tau q) ^ 2).
      assert (Hnonneg : 0 <= Aq).
      { unfold Aq.
        apply Rmult_le_pos.
        - exact Hcoef9.
        - replace ((xi q + 25 / 9 * tau q) ^ 2)
            with ((xi q + 25 / 9 * tau q) * (xi q + 25 / 9 * tau q)) by ring.
          apply Rle_0_sqr. }
      assert (Hneg : - Aq <= 0) by lra.
      assert (Hle1 : - Aq + (25 / 18) * (tau q) ^ 2 <= 0 + (25 / 18) * (tau q) ^ 2).
      { apply Rplus_le_compat_r; exact Hneg. }
      rewrite Rplus_0_l in Hle1.
      assert (Hsqtau : (tau q) ^ 2 <= Btau ^ 2).
      { unfold Rabs in Htau; destruct (Rcase_abs (tau q)); nra. }
      assert (Hbt : (25 / 18) * (tau q) ^ 2 <= rhs).
      { unfold rhs; apply Rmult_le_compat_l; [exact Hcoef25 | exact Hsqtau]. }
      exact (Rle_trans _ _ _ Hle1 Hbt). }
    assert (Hdiff0 :
        0 <= sumN Q (fun q => wq q * rhs -
          wq q * ((1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2))).
    { apply sumN_nonneg_base; intros q Hq.
      specialize (Hw_nonneg q Hq).
      specialize (HfC q Hq).
      assert (Hrhs_m_f : 0 <= rhs - ((1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)) by lra.
      assert (Hw_mul : wq q * rhs - wq q * ((1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)
                       = wq q * (rhs - ((1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2))) by ring.
      rewrite Hw_mul.
      apply Rmult_le_pos; assumption. }
    rewrite sumN_minus in Hdiff0.
    rewrite (sumN_scale_r Q rhs wq) in Hdiff0.
    rewrite Hw_sum in Hdiff0.
    rewrite Rmult_1_l in Hdiff0.
    assert (Hle : sumN Q (fun q => wq q *
        ((1 / 2) * (xi q) ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)) <= rhs) by lra.
    exact Hle.
Qed.
