From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_log_rho (sigpi sigmu tau xi : R) : R :=
  ln (sigmu / sigpi) - (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2.

Definition step09_log_rho_completion (sigpi sigmu tau xi : R) : R :=
  ln (sigmu / sigpi)
  - (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2) *
      (xi + sigmu * tau / (sigmu ^ 2 - sigpi ^ 2)) ^ 2
  + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)).

Definition step09_rho (sigpi sigmu tau xi : R) : R :=
  exp (step09_log_rho sigpi sigmu tau xi).

Definition step09_Crho (sigpi sigmu Btau : R) : R :=
  (sigmu / sigpi) * exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).

Theorem v0166_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (sigpi sigmu Btau tau : R)
         (tau_q : nat -> R) (xi : R),
    sigmu > sigpi ->
    sigpi > 0 ->
    Rabs tau <= Btau ->
    0 <= Btau ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau_q q) <= Btau) ->
    step09_log_rho sigpi sigmu tau xi = step09_log_rho_completion sigpi sigmu tau xi
    /\ 0 < sigmu ^ 2 - sigpi ^ 2
    /\ - (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2) < 0
    /\ step09_log_rho sigpi sigmu tau xi <= ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
    /\ step09_rho sigpi sigmu tau xi <= step09_Crho sigpi sigmu Btau
    /\ step09_log_rho (4 / 5) 1 tau xi = ln (5 / 4) - 9 / 32 * (xi + 25 / 9 * tau) ^ 2 + 25 / 18 * tau ^ 2
    /\ sumN Q (fun q => wq q * step09_rho sigpi sigmu (tau_q q) xi) <= step09_Crho sigpi sigmu Btau.
Proof.
  intros Q wq sigpi sigmu Btau tau tau_q xi
         Hmu_gt Hspi_pos Htau_bd HBtau_nonneg Hsum Hwq_nonneg Htau_q_bd.

  assert (Hspi_nz : sigpi <> 0) by lra.
  assert (HDpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
  assert (HD_nz : sigmu ^ 2 - sigpi ^ 2 <> 0) by lra.

  assert (Hgen_any : forall t : R,
    step09_log_rho sigpi sigmu t xi = step09_log_rho_completion sigpi sigmu t xi).
  { intro t.
    unfold step09_log_rho, step09_log_rho_completion.
    field; repeat split; try assumption; try lra; try nra.
  }

  assert (Hcoefneg : - (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2) < 0).
  { assert (Hdivpos : 0 < (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      - exact HDpos.
      - apply Rinv_0_lt_compat. nra.
    }
    lra.
  }

  assert (Hlog_bound_any : forall t : R,
    step09_log_rho sigpi sigmu t xi <=
      ln (sigmu / sigpi) + t ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
  { intro t.
    rewrite (Hgen_any t).
    set (D := sigmu ^ 2 - sigpi ^ 2).
    set (u := xi + sigmu * t / D).
    set (c := D / (2 * sigpi ^ 2)).
    assert (Hcpos : 0 < c).
    { unfold c. unfold Rdiv. apply Rmult_lt_0_compat.
      - unfold D. exact HDpos.
      - apply Rinv_0_lt_compat. nra.
    }
    assert (Hc_nonneg : 0 <= c) by (left; exact Hcpos).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hprod : 0 <= c * u ^ 2) by
      (apply Rmult_le_pos; [exact Hc_nonneg | exact Hu2]).
    set (B := c * u ^ 2).
    assert (HB : 0 <= B) by (unfold B; exact Hprod).
    apply Rplus_le_compat_r.
    set (A := ln (sigmu / sigpi)).
    assert (HnegB : - B <= 0).
    { rewrite <- Ropp_0.
      apply Ropp_le_contravar.
      exact HB.
    }
    assert (Hle : A - B <= A).
    { replace (A - B) with (A + (- B)) by ring.
      rewrite <- (Rplus_0_r A) at 2.
      apply Rplus_le_compat_l.
      exact HnegB.
    }
    exact Hle.
  }

  assert (Hratio_pos : 0 < sigmu / sigpi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat; lra.
  }

  assert (Hexp_const :
    exp (ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
    = (sigmu / sigpi) * exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
  { rewrite exp_plus.
    rewrite (exp_ln (sigmu / sigpi) Hratio_pos).
    reflexivity.
  }

  assert (HRho_bound_any : forall t : R, Rabs t <= Btau ->
    step09_rho sigpi sigmu t xi <= step09_Crho sigpi sigmu Btau).
  { intros t Ht.
    assert (Htsq : t ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Ht; destruct (Rcase_abs t); nra).
    assert (Hdivle :
      t ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
      Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. lra.
      - exact Htsq.
    }
    assert (HlogB :
      step09_log_rho sigpi sigmu t xi <=
        ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { assert (Hplusle :
        ln (sigmu / sigpi) + t ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
        ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
      { apply Rplus_le_compat_l. exact Hdivle. }
      exact (Rle_trans _ _ _ (Hlog_bound_any t) Hplusle).
    }
    assert (Hexp_le :
      exp (step09_log_rho sigpi sigmu t xi) <=
      exp (ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
    { destruct (Rlt_le_dec (step09_log_rho sigpi sigmu t xi)
          (ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq : step09_log_rho sigpi sigmu t xi =
            ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
        { apply Rle_antisym; [exact HlogB | exact Hge]. }
        right. exact (f_equal exp Heq).
    }
    unfold step09_rho, step09_Crho.
    rewrite <- Hexp_const.
    exact Hexp_le.
  }

  assert (Hcanonical :
    step09_log_rho (4 / 5) 1 tau xi =
    ln (5 / 4) - 9 / 32 * (xi + 25 / 9 * tau) ^ 2 + 25 / 18 * tau ^ 2).
  { unfold step09_log_rho.
    replace (1 / (4 / 5)) with (5 / 4)
      by (field; repeat split; try lra; try nra).
    field; repeat split; try lra; try nra.
  }

  assert (Hsum_bound :
    sumN Q (fun q => wq q * step09_rho sigpi sigmu (tau_q q) xi) <=
      step09_Crho sigpi sigmu Btau).
  { set (Crho := step09_Crho sigpi sigmu Btau).
    assert (Hdiff : 0 <= sumN Q (fun q =>
        wq q * Crho - wq q * step09_rho sigpi sigmu (tau_q q) xi)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq0 : 0 <= wq q) by exact (Hwq_nonneg q Hq).
      assert (Hrq : step09_rho sigpi sigmu (tau_q q) xi <= Crho).
      { unfold Crho. apply HRho_bound_any. exact (Htau_q_bd q Hq). }
      replace (wq q * Crho - wq q * step09_rho sigpi sigmu (tau_q q) xi)
        with (wq q * (Crho - step09_rho sigpi sigmu (tau_q q) xi)) by ring.
      apply Rmult_le_pos.
      - exact Hwq0.
      - lra.
    }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact (Hgen_any tau).
  - exact HDpos.
  - exact Hcoefneg.
  - exact (Hlog_bound_any tau).
  - exact (HRho_bound_any tau Htau_bd).
  - exact Hcanonical.
  - exact Hsum_bound.
Qed.
