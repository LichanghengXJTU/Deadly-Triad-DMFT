From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0123_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq f : nat -> R)
         (C gamma sigma_pi sigma_mu0 m_pi m_mu0 a : R) (Bnat : nat),
    0 < gamma ->
    0 < sigma_pi ->
    0 < sigma_mu0 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> f q <= C) ->
    (forall L : R, 0 < L ->
       let r := L / ((1 - (1 / 4)) * L + (1 / 4)) in
       0 < r /\ r <= 4 / 3 /\
       (1 / (1 - (1 / 4)) - r =
        (1 / 4) / ((1 - (1 / 4)) * ((1 - (1 / 4)) * L + (1 / 4))))) /\
    (rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a =
       rho_mix_rational (1 / 4)
         (likelihood_pi_over_mu0 sigma_pi sigma_mu0 (a - m_pi) (a - m_mu0))) /\
    (0 < rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a /\
     rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a <= 4 / 3) /\
    (mu_mix_pdf (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a *
       rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a =
     gauss_pdf m_pi sigma_pi a /\
     mu_mix_pdf (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a *
       (rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a ^ 2) <=
     (4 / 3) * gauss_pdf m_pi sigma_pi a) /\
    (sumN Q (fun q : nat => wq q * f q) <= C) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (gamma ^ 2 * (1 / (1 - (1 / 4))) = (4 / 3) * gamma ^ 2) /\
    (((1 / (1 - (1 / 4))) ^ 2) ^ Bnat = ((4 / 3) ^ 2) ^ Bnat).
Proof.
  intros Q wq f C gamma sigma_pi sigma_mu0 m_pi m_mu0 a Bnat
         Hgamma Hsigpi Hsigmu0 Hwq Hsum Hf.
  assert (Heps_pos : 0 < (1 / 4 : R)) by lra.
  assert (Heps_lt : (1 / 4 : R) < 1) by lra.
  pose proof
    (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
       (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a
       Heps_pos Heps_lt Hsigpi Hsigmu0) as Heq43.
  cbv zeta in Heq43.
  destruct Heq43 as [Hrho_eq [[Hrho_pos Hrho_le] [Hcanon [Hmu_eq Hmu_sq]]]].
  repeat match goal with |- _ /\ _ => split end.
  - intros L HL.
    cbv zeta.
    repeat match goal with |- _ /\ _ => split end.
    + unfold Rdiv.
      apply Rmult_lt_0_compat.
      * exact HL.
      * apply Rinv_0_lt_compat; lra.
    + assert (Hden : 0 < (1 - (1 / 4)) * L + (1 / 4)) by lra.
      apply (Rmult_le_reg_r ((1 - (1 / 4)) * L + (1 / 4))); [exact Hden |].
      replace (L / ((1 - (1 / 4)) * L + (1 / 4)) *
               ((1 - (1 / 4)) * L + (1 / 4))) with L
        by (field; repeat split; try lra; try nra; try (apply Rgt_not_eq; lra)).
      replace (4 / 3 * ((1 - (1 / 4)) * L + (1 / 4))) with (L + 1 / 3)
        by (field; repeat split; try lra; try nra; try (apply Rgt_not_eq; lra)).
      lra.
    + field; repeat split; try lra; try nra; try (apply Rgt_not_eq; lra).
  - exact Hrho_eq.
  - exact Hrho_pos.
  - rewrite Hcanon in Hrho_le; exact Hrho_le.
  - exact Hmu_eq.
  - rewrite Hcanon in Hmu_sq; exact Hmu_sq.
  - assert (Hdiff : 0 <= sumN Q (fun q : nat => wq q * C - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwq q Hq).
      specialize (Hf q Hq).
      replace (wq q * C - wq q * f q) with (wq q * (C - f q)) by ring.
      apply Rmult_le_pos; [exact Hwq | lra]. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
  - exact Hcanon.
  - rewrite Hcanon; ring.
  - rewrite Hcanon; reflexivity.
Qed.
