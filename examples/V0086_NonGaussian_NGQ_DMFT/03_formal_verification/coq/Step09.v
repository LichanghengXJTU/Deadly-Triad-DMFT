From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_rho (eps m_pi m_mu0 sig_pi sig_mu0 : R) (a : nat -> R) (q : nat) : R :=
  rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q).

Definition Step09_rho_rat (eps Lval : R) : R :=
  Lval / ((1 - eps) * Lval + eps).

Theorem v0086_ngq_step09_compact_measure_pole_elimination
  (eps m_pi m_mu0 sig_pi sig_mu0 : R)
  (Q : nat) (a : nat -> R) (wq : nat -> R) :
  0 < eps ->
  eps < 1 ->
  0 < sig_pi ->
  0 < sig_mu0 ->
  eps = 1 / 4 ->
  sumN Q wq = 1 ->
  sumN Q (fun q => wq q * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) = 1 ->
  (forall q, (q < Q)%nat -> 0 <= wq q) ->
  (forall q, (q < Q)%nat ->
     0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q /\
     Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q <= 1 / (1 - eps)) /\
  (1 / (1 - eps) = 4 / 3) /\
  (forall q, (q < Q)%nat ->
     (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2 <=
       (1 / (1 - eps)) * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) /\
  (sumN Q (fun q => wq q * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2) <=
     1 / (1 - eps)) /\
  (sumN Q (fun q => wq q * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2) <=
     4 / 3) /\
  (forall Lval, 0 < Lval ->
     1 / (1 - eps) - Step09_rho_rat eps Lval =
       eps / ((1 - eps) * ((1 - eps) * Lval + eps)) /\
     0 < 1 / (1 - eps) - Step09_rho_rat eps Lval) /\
  (forall B : nat, (1 / (1 - eps)) ^ (2 * B) = (4 / 3) ^ (2 * B)).
Proof.
  intros Heps0 Heps1 Hsigpi Hsigmu Heps14 Hsumw Hmean Hw_nonneg.
  assert (Hrho_bounds : forall q, (q < Q)%nat ->
      0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q /\
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q <= 1 / (1 - eps)).
  { intros q Hq.
    unfold Step09_rho.
    destruct (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a q) Heps0 Heps1 Hsigpi Hsigmu)
      as [_ [Hb _]].
    exact Hb.
  }
  assert (Hrho_sq_all : forall q, (q < Q)%nat ->
      (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2 <=
        (1 / (1 - eps)) * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q).
  { intros q Hq.
    destruct (Hrho_bounds q Hq) as [Hpos Hle].
    apply (Rmult_le_reg_r (1 - eps)).
    { lra. }
    replace (((1 / (1 - eps)) * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) * (1 - eps))
      with (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) by (field; lra).
    assert (Htmp0 :
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q * (1 - eps) <=
      (1 / (1 - eps)) * (1 - eps)).
    { apply Rmult_le_compat_r; [lra | exact Hle]. }
    replace ((1 / (1 - eps)) * (1 - eps)) with 1 in Htmp0 by (field; lra).
    assert (Htmp1 :
      (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q * (1 - eps)) *
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q <=
      1 * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q).
    { apply Rmult_le_compat_r; [lra | exact Htmp0]. }
    nra.
  }
  assert (Hcanon : 1 / (1 - eps) = 4 / 3).
  { rewrite Heps14. field; lra. }
  assert (Hweighted :
    sumN Q (fun q => wq q * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2) <=
      1 / (1 - eps)).
  { assert (Hdiff_nonneg :
      0 <= sumN Q (fun q =>
        (1 / (1 - eps)) * (wq q * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) -
        wq q * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2)).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hw_nonneg q Hq) as Hwq.
      pose proof (Hrho_sq_all q Hq) as Hsq.
      assert (Hle :
        wq q * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q) ^ 2 <=
        wq q * ((1 / (1 - eps)) * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q)).
      { apply Rmult_le_compat_l; [exact Hwq | exact Hsq]. }
      replace (wq q * ((1 / (1 - eps)) * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q))
        with ((1 / (1 - eps)) * (wq q * Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a q))
        in Hle by (field; lra).
      lra.
    }
    rewrite sumN_minus in Hdiff_nonneg.
    rewrite sumN_scale_l in Hdiff_nonneg.
    rewrite Hmean in Hdiff_nonneg.
    assert (Hc1 : (1 / (1 - eps)) * 1 = 1 / (1 - eps)) by apply Rmult_1_r.
    rewrite Hc1 in Hdiff_nonneg.
    lra.
  }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrho_bounds.
  - exact Hcanon.
  - exact Hrho_sq_all.
  - exact Hweighted.
  - rewrite <- Hcanon; exact Hweighted.
  - intros Lval HLpos.
    assert (Hone : 0 < 1 - eps) by lra.
    assert (Hprodpos : 0 < (1 - eps) * Lval) by (apply Rmult_lt_0_compat; lra).
    assert (HdenT : 0 < (1 - eps) * Lval + eps) by lra.
    assert (Hid :
      1 / (1 - eps) - Step09_rho_rat eps Lval =
        eps / ((1 - eps) * ((1 - eps) * Lval + eps))).
    { unfold Step09_rho_rat.
      field; repeat split; try lra; try nra; try assumption. }
    split.
    + exact Hid.
    + rewrite Hid.
      unfold Rdiv.
      apply Rmult_lt_0_compat.
      * exact Heps0.
      * apply Rinv_0_lt_compat.
        apply Rmult_lt_0_compat; assumption.
  - intros B.
    rewrite Hcanon.
    reflexivity.
Qed.
