From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_log_core (xi tau : R) : R :=
  (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2.

Definition step09_rho (xi tau : R) : R :=
  (5 / 4) * exp (step09_log_core xi tau).

Definition step09_Cbound (Btau : R) : R :=
  (5 / 4) * exp ((25 / 18) * Btau ^ 2).

Theorem v0192_ngq_step09_compact_measure_pole_elimination :
  forall (Qp : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Qp wq = 1 ->
    (forall q : nat, (q < Qp)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Qp)%nat -> Rabs (tau q) <= Btau) ->
    0 <= Btau ->
    (forall x t : R,
        step09_log_core x t =
        - ((9 / 32) * (x + (25 / 9) * t) ^ 2) + (25 / 18) * t ^ 2) /\
    (forall q : nat, 0 < step09_rho (xi q) (tau q)) /\
    (forall q : nat, (q < Qp)%nat ->
        step09_rho (xi q) (tau q) <= step09_Cbound Btau) /\
    sumN Qp (fun q => wq q * step09_rho (xi q) (tau q)) <= step09_Cbound Btau.
Proof.
  intros Qp wq xi tau Btau Hsum Hw_nonneg Htau_bd HBtau.

  assert (Hcomp :
    forall x t : R,
      step09_log_core x t =
      - ((9 / 32) * (x + (25 / 9) * t) ^ 2) + (25 / 18) * t ^ 2).
  { intros x t.
    unfold step09_log_core.
    field; repeat split; lra. }

  assert (Hpos :
    forall q : nat, 0 < step09_rho (xi q) (tau q)).
  { intros q.
    unfold step09_rho.
    apply Rmult_lt_0_compat.
    - lra.
    - apply exp_pos. }

  assert (Hrho_upper :
    forall q : nat, (q < Qp)%nat ->
      step09_rho (xi q) (tau q) <= step09_Cbound Btau).
  { intros q Hq.
    pose proof (Htau_bd q Hq) as Habs_tau.
    assert (Hsq_tau : (tau q) ^ 2 <= Btau ^ 2).
    { unfold Rabs in Habs_tau.
      destruct (Rcase_abs (tau q)) as [Hlt | Hge].
      - nra.
      - assert (Hnonneg_tau : 0 <= tau q) by lra.
        nra. }
    assert (Hcore_le :
      step09_log_core (xi q) (tau q) <= (25 / 18) * Btau ^ 2).
    { rewrite (Hcomp (xi q) (tau q)).
      set (u := xi q + (25 / 9) * tau q).
      assert (Hu2 : 0 <= u ^ 2) by nra.
      assert (Hcu : 0 <= (9 / 32) * u ^ 2)
        by (apply Rmult_le_pos; [lra | exact Hu2]).
      assert (Hneg : - ((9 / 32) * u ^ 2) <= 0) by lra.
      assert (Hscale :
        (25 / 18) * (tau q) ^ 2 <= (25 / 18) * Btau ^ 2)
        by (apply Rmult_le_compat_l; [lra | exact Hsq_tau]).
      lra. }
    assert (Hexp_le :
      exp (step09_log_core (xi q) (tau q)) <=
      exp ((25 / 18) * Btau ^ 2)).
    { destruct (Rlt_le_dec (step09_log_core (xi q) (tau q))
                           ((25 / 18) * Btau ^ 2)) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq :
          step09_log_core (xi q) (tau q) = (25 / 18) * Btau ^ 2) by lra.
        rewrite Heq. right. reflexivity. }
    unfold step09_rho, step09_Cbound.
    apply Rmult_le_compat_l; [lra | exact Hexp_le]. }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hcomp.
  - exact Hpos.
  - exact Hrho_upper.
  - assert (Hdiff :
      0 <= sumN Qp (fun q =>
          wq q * step09_Cbound Btau -
          wq q * step09_rho (xi q) (tau q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hw_nonneg q Hq) as Hwq.
      pose proof (Hrho_upper q Hq) as Hrq.
      assert (Hmul :
        wq q * step09_rho (xi q) (tau q) <=
        wq q * step09_Cbound Btau).
      { apply Rmult_le_compat_l; [exact Hwq | exact Hrq]. }
      lra. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
