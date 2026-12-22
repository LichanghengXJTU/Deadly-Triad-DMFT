From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0102_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (Q : nat) (wq f : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    0 < likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> f q <= 1 / (1 - eps)) ->
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       rho_mix_rational eps
         (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))) /\
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) /\
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
     gauss_pdf m_pi sig_pi a) /\
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
     (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a) /\
    (0 < (1 - eps) *
       likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) + eps) /\
    (sumN Q (fun q : nat => wq q * f q) <= 1 / (1 - eps)).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q wq f
         Heps0 Heps1 Hspi Hsmuth H_Lpos Hw_sum Hwq_nonneg Hf_le.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps0 Heps1 Hspi Hsmuth) as H43.
  cbv zeta in H43.
  destruct H43 as (Hrhoeq & Hrhobounds & Hcanon & Hdens).
  destruct Hrhobounds as (Hrho_gt0 & Hrho_le).
  destruct Hdens as (Hmu_eq & Hmu_sq_le).
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrhoeq.
  - exact Hrho_gt0.
  - exact Hrho_le.
  - exact Hcanon.
  - exact Hmu_eq.
  - exact Hmu_sq_le.
  - assert (Hprod : 0 < (1 - eps) *
         likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)).
    { apply Rmult_lt_0_compat; [lra | exact H_Lpos]. }
    lra.
  - set (C := 1 / (1 - eps)) in *.
    assert (Hdiff : 0 <= sumN Q (fun q : nat => wq q * C - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwq_nonneg q Hq).
      specialize (Hf_le q Hq).
      assert (HCf : 0 <= C - f q) by lra.
      rewrite <- (Rmult_minus_distr_l (wq q) C (f q)).
      apply Rmult_le_pos; assumption. }
    rewrite sumN_minus, sumN_scale_r, Hw_sum in Hdiff.
    lra.
Qed.
