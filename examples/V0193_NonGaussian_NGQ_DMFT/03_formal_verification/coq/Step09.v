From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_L (xi tau : R) : R :=
  xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2.

Definition Step09_rho (xi tau : R) : R :=
  (5 / 4) * exp (Step09_L xi tau).

Definition Step09_bound (Btau : R) : R :=
  (5 / 4) * exp ((25 / 18) * Btau ^ 2).

Theorem v0193_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall q, (q < Q)%nat ->
       Step09_L (xi q) (tau q) =
       - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
         + (25 / 18) * (tau q) ^ 2) /\
    (forall q, (q < Q)%nat ->
       Step09_L (xi q) (tau q) <= (25 / 18) * (tau q) ^ 2) /\
    sumN Q (fun q => wq q * Step09_rho (xi q) (tau q))
      <= Step09_bound Btau.
Proof.
  intros Q wq tau xi Btau Hsum HB Hwq Htau.
  assert (Hid : forall q, (q < Q)%nat ->
       Step09_L (xi q) (tau q) =
       - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
         + (25 / 18) * (tau q) ^ 2).
  { intros q Hq.
    unfold Step09_L.
    field; repeat split; try lra; try nra.
  }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hid.
  - intros q Hq.
    rewrite (Hid q Hq).
    set (u := xi q + (25 / 9) * tau q).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hcoef : 0 <= (9 / 32) * u ^ 2)
      by (apply Rmult_le_pos; [lra | exact Hu2]).
    lra.
  - unfold Step09_bound.
    set (C := (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
    assert (Hrho : forall q, (q < Q)%nat ->
               Step09_rho (xi q) (tau q) <= C).
    { intros q Hq.
      unfold Step09_rho.
      assert (Hle_tau :
        Step09_L (xi q) (tau q) <= (25 / 18) * (tau q) ^ 2).
      { rewrite (Hid q Hq).
        set (u := xi q + (25 / 9) * tau q).
        assert (Hu2 : 0 <= u ^ 2) by nra.
        assert (Hcoef : 0 <= (9 / 32) * u ^ 2)
          by (apply Rmult_le_pos; [lra | exact Hu2]).
        lra.
      }
      assert (Habs : Rabs (tau q) <= Btau)
        by (apply Htau; exact Hq).
      assert (Htau2 : (tau q) ^ 2 <= Btau ^ 2)
        by (unfold Rabs in Habs; destruct (Rcase_abs (tau q)); nra).
      assert (Hle2 : (25 / 18) * (tau q) ^ 2 <= (25 / 18) * Btau ^ 2)
        by (apply Rmult_le_compat_l; [lra | exact Htau2]).
      assert (HleB :
        Step09_L (xi q) (tau q) <= (25 / 18) * Btau ^ 2) by lra.
      assert (Hexp :
        exp (Step09_L (xi q) (tau q)) <= exp ((25 / 18) * Btau ^ 2)).
      { destruct (Rlt_le_dec
            (Step09_L (xi q) (tau q))
            ((25 / 18) * Btau ^ 2)) as [Hlt | Hge].
        - apply Rlt_le. apply exp_increasing. exact Hlt.
        - assert (Heq :
            Step09_L (xi q) (tau q) = (25 / 18) * Btau ^ 2) by lra.
          rewrite Heq. apply Rle_refl.
      }
      apply Rmult_le_compat_l; [lra | exact Hexp].
    }
    assert (Hdiff :
      0 <= sumN Q
             (fun q => wq q * C - wq q * Step09_rho (xi q) (tau q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq_nn : 0 <= wq q) by (apply Hwq; exact Hq).
      assert (Hrle : Step09_rho (xi q) (tau q) <= C)
        by (apply Hrho; exact Hq).
      replace (wq q * C - wq q * Step09_rho (xi q) (tau q))
        with (wq q * (C - Step09_rho (xi q) (tau q))) by ring.
      apply Rmult_le_pos; [exact Hwq_nn | lra].
    }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    replace (1 * C) with C in Hdiff by ring.
    lra.
Qed.
