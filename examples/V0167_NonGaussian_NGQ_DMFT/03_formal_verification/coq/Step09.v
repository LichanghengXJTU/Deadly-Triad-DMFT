From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_log_exponent (tau xi : R) : R :=
  (1 / 2) * xi ^ 2 - (25 / 32) * (tau + xi) ^ 2.

Definition Step09_rho_can (tau xi : R) : R :=
  (5 / 4) * exp (Step09_log_exponent tau xi).

Definition Step09_rho_max (Btau : R) : R :=
  (5 / 4) * exp ((25 / 18) * Btau ^ 2).

Lemma Step09_exp_le : forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y Hxy.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - left. apply exp_increasing. exact Hlt.
  - assert (Heq : x = y) by lra.
    rewrite Heq. right. reflexivity.
Qed.

Lemma Step09_completion_canonical :
  forall tau xi : R,
    Step09_log_exponent tau xi =
      (-(9 / 32)) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2.
Proof.
  intros tau xi.
  unfold Step09_log_exponent.
  field; repeat split; try lra.
Qed.

Lemma Step09_rho_bound :
  forall tau xi Btau : R,
    0 <= Btau ->
    Rabs tau <= Btau ->
    Step09_rho_can tau xi <= Step09_rho_max Btau.
Proof.
  intros tau xi Btau HB Htau.
  unfold Step09_rho_can, Step09_rho_max.
  apply Rmult_le_compat_l.
  { lra. }
  apply Step09_exp_le.
  rewrite (Step09_completion_canonical tau xi).
  set (u := xi + (25 / 9) * tau).
  assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
  assert (Htau2 : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Htau.
    destruct (Rcase_abs tau); nra. }
  assert (Hneg : (-(9 / 32)) * u ^ 2 <= 0).
  { assert (Hpos : 0 <= (9 / 32) * u ^ 2).
    { apply Rmult_le_pos; [lra | exact Hu2]. }
    lra. }
  assert (Hscale : (25 / 18) * tau ^ 2 <= (25 / 18) * Btau ^ 2).
  { apply Rmult_le_compat_l; [lra | exact Htau2]. }
  lra.
Qed.

Theorem v0167_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    (0 < Q)%nat ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    0 <= Btau ->
    (forall t x : R,
       Step09_log_exponent t x =
         (-(9 / 32)) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
    /\ (forall q : nat, (q < Q)%nat ->
          Step09_rho_can (tau q) (xi q) <= Step09_rho_max Btau)
    /\ (sumN Q (fun q : nat => wq q * Step09_rho_can (tau q) (xi q))
          <= Step09_rho_max Btau).
Proof.
  intros Q wq tau xi Btau HQ Hwq Hsum Htau HB.
  repeat match goal with |- _ /\ _ => split end.
  - intros t x.
    apply Step09_completion_canonical.
  - intros q Hq.
    apply Step09_rho_bound; [exact HB | apply Htau; exact Hq].
  - assert (Hrho_b : forall q : nat, (q < Q)%nat ->
        Step09_rho_can (tau q) (xi q) <= Step09_rho_max Btau).
    { intros q Hq.
      apply Step09_rho_bound; [exact HB | apply Htau; exact Hq]. }
    assert (Hdiff : 0 <= sumN Q (fun q : nat =>
         wq q * Step09_rho_max Btau -
         wq q * Step09_rho_can (tau q) (xi q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwq q Hq).
      specialize (Hrho_b q Hq).
      assert (Hfactor : 0 <=
        wq q * (Step09_rho_max Btau - Step09_rho_can (tau q) (xi q))).
      { apply Rmult_le_pos; [exact Hwq | lra]. }
      replace (wq q * Step09_rho_max Btau -
               wq q * Step09_rho_can (tau q) (xi q))
        with (wq q * (Step09_rho_max Btau - Step09_rho_can (tau q) (xi q)))
        by ring.
      exact Hfactor. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
