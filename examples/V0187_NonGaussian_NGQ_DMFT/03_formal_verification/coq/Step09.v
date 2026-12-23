From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0187_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall q : nat, (q < Q)%nat ->
      (1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2
      = - ((9 / 32) * (xi q + (25 / 9) * tau q) ^ 2)
        + (25 / 18) * tau q ^ 2) /\
    (forall q : nat, (q < Q)%nat ->
      ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
        + (25 / 18) * tau q ^ 2
      <= ln (5 / 4) + (25 / 18) * Btau ^ 2) /\
    sumN Q (fun q : nat =>
      wq q * (ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
              + (25 / 18) * tau q ^ 2))
    <= ln (5 / 4) + (25 / 18) * Btau ^ 2.
Proof.
  intros Q wq xi tau Btau Hw Hwnn HB Htau.
  assert (Hpoint : forall q : nat, (q < Q)%nat ->
      ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
        + (25 / 18) * tau q ^ 2
      <= ln (5 / 4) + (25 / 18) * Btau ^ 2).
  { intros q Hq.
    specialize (Htau q Hq).
    set (u := xi q + (25 / 9) * tau q).
    assert (Hsq : tau q ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Htau; destruct (Rcase_abs (tau q)); nra).
    assert (Hu : 0 <= u ^ 2) by (simpl; nra).
    assert (Hc9 : 0 < 9 / 32).
    { unfold Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]. }
    assert (Hprod : 0 <= (9 / 32) * u ^ 2)
      by (apply Rmult_le_pos; [apply Rlt_le; exact Hc9 | exact Hu]).
    assert (Hneg : - ((9 / 32) * u ^ 2) <= 0) by lra.
    assert (Hc25 : 0 <= 25 / 18).
    { unfold Rdiv. apply Rmult_le_pos; [lra | apply Rlt_le; apply Rinv_0_lt_compat; lra]. }
    assert (Htbound : (25 / 18) * tau q ^ 2 <= (25 / 18) * Btau ^ 2)
      by (apply Rmult_le_compat_l; [exact Hc25 | exact Hsq]).
    try lra; try nra. }
  repeat match goal with |- _ /\ _ => split end.
  - intros q Hq.
    simpl.
    field; try (repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra));
      try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - exact Hpoint.
  - assert (Hdiff : 0 <=
        sumN Q (fun q : nat =>
          wq q * (ln (5 / 4) + (25 / 18) * Btau ^ 2) -
          wq q * (ln (5 / 4) - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
                  + (25 / 18) * tau q ^ 2))).
    { apply sumN_nonneg_base. intros q Hq.
      specialize (Hwnn q Hq).
      specialize (Hpoint q Hq).
      rewrite <- Rmult_minus_distr_l.
      apply Rmult_le_pos.
      - exact Hwnn.
      - lra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw in Hdiff.
    lra.
Qed.
