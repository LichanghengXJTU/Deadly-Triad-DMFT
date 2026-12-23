From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0168_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    and
      (forall (x t : R),
        (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
        - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
      (and
        (forall q, (q < Q)%nat ->
          (5 / 4) * exp ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)
          <= (5 / 4) * exp ((25 / 18) * Btau ^ 2))
        (sumN Q (fun q =>
          wq q * ((5 / 4) * exp ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)))
          <= (5 / 4) * exp ((25 / 18) * Btau ^ 2))).
Proof.
  intros Q wq tau xi Btau Hsum Hwq_nonneg HBpos Htau_abs.
  set (step09_Rub := (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
  assert (Hcomp : forall (x t : R),
      (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
      - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2).
  { intros x t. field; repeat split; try lra; try nra. }
  assert (Hbound : forall q, (q < Q)%nat ->
      (5 / 4) * exp ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)
      <= step09_Rub).
  { intros q Hq.
    pose proof (Htau_abs q Hq) as Htq.
    assert (Htau_sq : tau q ^ 2 <= Btau ^ 2).
    { unfold Rabs in Htq. destruct (Rcase_abs (tau q)); nra. }
    assert (Hexpo_le :
      (1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2
      <= (25 / 18) * Btau ^ 2).
    { rewrite (Hcomp (xi q) (tau q)).
      set (step09_u := xi q + (25 / 9) * tau q).
      assert (Hu2 : 0 <= step09_u ^ 2) by nra.
      assert (Hc : 0 <= (9 / 32) * step09_u ^ 2).
      { apply Rmult_le_pos; [lra | exact Hu2]. }
      assert (Htau_bd : (25 / 18) * tau q ^ 2 <= (25 / 18) * Btau ^ 2).
      { apply Rmult_le_compat_l; [lra | exact Htau_sq]. }
      lra. }
    assert (Hexp_le :
      exp ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)
      <= exp ((25 / 18) * Btau ^ 2)).
    { destruct (Rlt_le_dec
         ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)
         ((25 / 18) * Btau ^ 2)) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq :
          (1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2
          = (25 / 18) * Btau ^ 2) by lra.
        rewrite Heq. right. reflexivity. }
    unfold step09_Rub.
    apply Rmult_le_compat_l; [lra | exact Hexp_le]. }
  repeat match goal with
         | |- and _ _ => split
         end.
  - exact Hcomp.
  - intros q Hq. exact (Hbound q Hq).
  - assert (Hdiff : 0 <= sumN Q (fun q =>
        wq q * step09_Rub -
        wq q * ((5 / 4) * exp ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hwq_nonneg q Hq) as Hwq_pos.
      pose proof (Hbound q Hq) as Hrho_le.
      set (step09_rho :=
        (5 / 4) * exp ((1 / 2) * xi q ^ 2 - (25 / 32) * (xi q + tau q) ^ 2)).
      replace (wq q * step09_Rub - wq q * step09_rho)
        with (wq q * (step09_Rub - step09_rho)) by ring.
      apply Rmult_le_pos.
      { exact Hwq_pos. }
      { unfold step09_rho. lra. } }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
