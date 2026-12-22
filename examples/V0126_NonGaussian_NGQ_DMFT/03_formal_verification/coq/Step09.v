From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0126_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (B Q : nat) (wq f : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> f q <= 1 / (1 - eps)) ->
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       rho_mix_rational eps
         (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))) /\
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       gauss_pdf m_pi sig_pi a /\
     mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
       (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a) /\
    ((1 / (1 - (1 / 4))) ^ B = (4 / 3) ^ B) /\
    sumN Q (fun q => wq q * f q) <= 1 / (1 - eps).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a B Q wq f
         H_eps_pos H_eps_lt H_sig_pi H_sig_mu0
         H_w_nonneg H_w_sum H_f_le.
  pose proof
    (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
       eps m_pi m_mu0 sig_pi sig_mu0 a
       H_eps_pos H_eps_lt H_sig_pi H_sig_mu0) as H43.
  destruct H43 as [Hrho_eq H43].
  destruct H43 as [Hrho_bound H43].
  destruct H43 as [Hcanon Hmu].
  destruct Hrho_bound as [Hrho_pos Hrho_le].
  destruct Hmu as [Hmu_eq Hmu_sq].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Hrho_eq.
  - exact Hrho_pos.
  - exact Hrho_le.
  - exact Hcanon.
  - exact Hmu_eq.
  - exact Hmu_sq.
  - rewrite Hcanon. reflexivity.
  - assert (Hdiff :
        0 <= sumN Q
          (fun q => wq q * (1 / (1 - eps)) - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (H_w_nonneg q Hq) as Hwq.
      pose proof (H_f_le q Hq) as Hfq.
      assert (Hmul :
        wq q * f q <= wq q * (1 / (1 - eps)))
        by (apply Rmult_le_compat_l; [exact Hwq | exact Hfq]).
      lra. }
    rewrite sumN_minus, sumN_scale_r, H_w_sum in Hdiff.
    lra.
Qed.
