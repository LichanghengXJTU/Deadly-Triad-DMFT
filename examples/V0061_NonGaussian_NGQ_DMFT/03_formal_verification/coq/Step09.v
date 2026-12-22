From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0061_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_q xi_q : nat -> R) (B_tau : R),
    0 <= B_tau ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_q q) <= B_tau) ->
    ( (forall xi tau : R,
          xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
          = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
            + (25 / 18) * tau ^ 2)
      /\ (forall xi tau : R,
             ln (5 / 4) + xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
             = ln (5 / 4)
               - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
               + (25 / 18) * tau ^ 2)
      /\ (forall (q : nat) (xi : R),
             (q < Q)%nat ->
             Rabs (tau_q q) <= B_tau ->
             (5 / 4) * exp (xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2)
             <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2))
      /\ (sumN Q
             (fun q : nat =>
                wq q * ((5 / 4) * exp (xi_q q ^ 2 / 2
                                      - (25 / 32) * (xi_q q + tau_q q) ^ 2)))
          <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2)) ).
Proof.
  intros Q wq tau_q xi_q B_tau HB Hw Hwq Htau.

  assert (Hcomp :
    forall xi tau : R,
      xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
        + (25 / 18) * tau ^ 2).
  { intros xi tau. field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra). }

  assert (Hlog :
    forall xi tau : R,
      ln (5 / 4) + xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      = ln (5 / 4)
        - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
        + (25 / 18) * tau ^ 2).
  { intros xi tau. field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra). }

  assert (Hsq_nonneg : forall x : R, 0 <= x ^ 2).
  { intros x. nra. }

  assert (Htau_sq :
    forall q : nat, (q < Q)%nat -> tau_q q ^ 2 <= B_tau ^ 2).
  { intros q Hq.
    specialize (Htau q Hq) as Habs.
    unfold Rabs in Habs; destruct (Rcase_abs (tau_q q)) as [Hlt0 | Hge0]; nra. }

  assert (Hpoint :
    forall (q : nat) (xi : R),
      (q < Q)%nat ->
      Rabs (tau_q q) <= B_tau ->
      (5 / 4) * exp (xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2)
      <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2)).
  {
    intros q xi Hq Habs.
    assert (Hsq : tau_q q ^ 2 <= B_tau ^ 2) by (apply Htau_sq; exact Hq).
    assert (Hid : xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2
                  = - ((9 / 32) * (xi + (25 / 9) * tau_q q) ^ 2)
                    + (25 / 18) * tau_q q ^ 2).
    { exact (Hcomp xi (tau_q q)). }

    assert (Hsqraw : 0 <= (xi + (25 / 9) * tau_q q) ^ 2) by apply Hsq_nonneg.
    assert (Hcoef : 0 <= 9 / 32) by lra.
    assert (Hnonneg : 0 <= (9 / 32) * (xi + (25 / 9) * tau_q q) ^ 2).
    { apply Rmult_le_pos; [exact Hcoef | exact Hsqraw]. }

    assert (Hneg_nonpos : - ((9 / 32) * (xi + (25 / 9) * tau_q q) ^ 2) <= 0)
      by lra.

    assert (Hle_V_tau :
      xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2
      <= (25 / 18) * tau_q q ^ 2).
    { rewrite Hid.
      rewrite (Rplus_comm (- ((9 / 32) * (xi + (25 / 9) * tau_q q) ^ 2))
                          ((25 / 18) * tau_q q ^ 2)).
      rewrite <- (Rplus_0_r ((25 / 18) * tau_q q ^ 2)) at 2.
      apply Rplus_le_compat_l.
      exact Hneg_nonpos. }

    assert (Hscale :
      (25 / 18) * tau_q q ^ 2 <= (25 / 18) * B_tau ^ 2).
    { apply Rmult_le_compat_l; [lra | exact Hsq]. }

    assert (Hexpr_le :
      xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2
      <= (25 / 18) * B_tau ^ 2).
    { apply (Rle_trans _ _ _ Hle_V_tau Hscale). }

    assert (Hexp_bound :
      exp (xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2)
      <= exp ((25 / 18) * B_tau ^ 2)).
    {
      destruct (Rlt_le_dec
        (xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2)
        ((25 / 18) * B_tau ^ 2)) as [Hlt | Hge].
      - left; apply exp_increasing; exact Hlt.
      - assert (Heq :
          xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2
          = (25 / 18) * B_tau ^ 2) by lra.
        rewrite Heq; right; reflexivity.
    }

    assert (Hc : 0 <= 5 / 4) by lra.
    exact (Rmult_le_compat_l (5 / 4)
             (exp (xi ^ 2 / 2 - (25 / 32) * (xi + tau_q q) ^ 2))
             (exp ((25 / 18) * B_tau ^ 2))
             Hc Hexp_bound).
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hcomp.
  - exact Hlog.
  - exact Hpoint.
  - set (Bnd := (5 / 4) * exp ((25 / 18) * B_tau ^ 2)).
    assert (Hdiff :
      0 <= sumN Q
        (fun q : nat =>
           wq q * Bnd
           - wq q * ((5 / 4) * exp (xi_q q ^ 2 / 2
                                    - (25 / 32) * (xi_q q + tau_q q) ^ 2)))).
    {
      apply sumN_nonneg_base; intros q Hq.
      assert (Hwq0 : 0 <= wq q) by (apply Hwq; exact Hq).
      set (Fq := (5 / 4) * exp (xi_q q ^ 2 / 2
                                - (25 / 32) * (xi_q q + tau_q q) ^ 2)).
      assert (Hfb : Fq <= Bnd).
      { unfold Fq, Bnd. exact (Hpoint q (xi_q q) Hq (Htau q Hq)). }
      assert (Hdiff0 : 0 <= Bnd - Fq) by lra.
      replace (wq q * Bnd - wq q * Fq)
        with (wq q * (Bnd - Fq)).
      { apply Rmult_le_pos; [exact Hwq0 | exact Hdiff0]. }
      ring.
    }
    rewrite sumN_minus in Hdiff.
    rewrite (sumN_scale_r Q Bnd wq) in Hdiff.
    rewrite Hw in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    set (S_sum := sumN Q
      (fun q : nat =>
         wq q * ((5 / 4) * exp (xi_q q ^ 2 / 2
                                - (25 / 32) * (xi_q q + tau_q q) ^ 2))))
      in Hdiff |- *.
    assert (Htmp : S_sum <= Bnd) by lra.
    exact Htmp.
Qed.
