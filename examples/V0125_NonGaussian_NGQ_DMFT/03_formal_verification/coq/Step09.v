From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0125_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a Lval : R)
         (Q : nat) (wq rho : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    0 < Lval ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q (fun q => wq q * rho q) = 1 ->
    (forall q, (q < Q)%nat -> rho q ^ 2 <= rho q / (1 - eps)) ->
    (1 / (1 - eps) - Lval / ((1 - eps) * Lval + eps) =
       eps / ((1 - eps) * ((1 - eps) * Lval + eps)))
    /\ (0 < eps / ((1 - eps) * ((1 - eps) * Lval + eps)))
    /\ (0 < Lval / ((1 - eps) * Lval + eps) /\
        Lval / ((1 - eps) * Lval + eps) <= 1 / (1 - eps))
    /\ (1 / (1 - (1 / 4)) = 4 / 3)
    /\ (forall B : nat,
          (1 / (1 - (1 / 4))) ^ (2 * B) = (4 / 3) ^ (2 * B))
    /\ (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps))
    /\ (sumN Q (fun q => wq q * rho q ^ 2) <= 1 / (1 - eps)).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Lval Q wq rho
         Heps_pos Heps_lt Hsigpi Hsigmu HL Hsumw Hw_nonneg Hmean Hsq.
  assert (Hdpos : 0 < 1 - eps) by lra.
  assert (HDpos : 0 < (1 - eps) * Lval + eps) by nra.
  assert (Hdenpos : 0 < (1 - eps) * ((1 - eps) * Lval + eps)).
  { apply Rmult_gt_0_compat; assumption. }

  assert (Hpole :
    1 / (1 - eps) - Lval / ((1 - eps) * Lval + eps) =
      eps / ((1 - eps) * ((1 - eps) * Lval + eps))).
  { field; repeat split; try lra; try nra. }

  assert (Hposdiff :
    0 < eps / ((1 - eps) * ((1 - eps) * Lval + eps))).
  { unfold Rdiv.
    apply Rmult_gt_0_compat.
    - exact Heps_pos.
    - apply Rinv_0_lt_compat. exact Hdenpos. }

  assert (HrhoL_pos : 0 < Lval / ((1 - eps) * Lval + eps)).
  { unfold Rdiv.
    apply Rmult_gt_0_compat.
    - exact HL.
    - apply Rinv_0_lt_compat. exact HDpos. }

  assert (HrhoL_le :
    Lval / ((1 - eps) * Lval + eps) <= 1 / (1 - eps)).
  { apply (Rmult_le_reg_r (1 - eps)); [exact Hdpos |].
    assert (Hone : (1 / (1 - eps)) * (1 - eps) = 1).
    { field; lra. }
    rewrite Hone.
    apply (Rmult_le_reg_r ((1 - eps) * Lval + eps)); [exact HDpos |].
    replace (((Lval / ((1 - eps) * Lval + eps)) * (1 - eps)) *
             ((1 - eps) * Lval + eps))
       with (Lval * (1 - eps))
       by (field; repeat split; try lra; try nra).
    replace (1 * ((1 - eps) * Lval + eps))
       with ((1 - eps) * Lval + eps) by ring.
    nra. }

  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps_pos Heps_lt Hsigpi Hsigmu) as H43.
  simpl in H43.
  destruct H43 as [Hrho_eq [Hrho_bounds [Hcanon Hdens]]].
  destruct Hrho_bounds as [Hmix_pos Hmix_le].

  assert (Hpow : forall B : nat,
    (1 / (1 - (1 / 4))) ^ (2 * B) = (4 / 3) ^ (2 * B)).
  { intro B. rewrite Hcanon. reflexivity. }

  assert (Hpoint : forall q, (q < Q)%nat ->
    wq q * rho q ^ 2 <= wq q * (rho q / (1 - eps))).
  { intros q Hq.
    specialize (Hw_nonneg q Hq).
    specialize (Hsq q Hq).
    apply Rmult_le_compat_l; assumption. }

  assert (Hdiff :
    0 <= sumN Q
      (fun q => wq q * (rho q / (1 - eps)) - wq q * rho q ^ 2)).
  { apply sumN_nonneg_base.
    intros q Hq.
    specialize (Hpoint q Hq).
    lra. }

  rewrite (sumN_minus Q (fun q => wq q * (rho q / (1 - eps)))
                     (fun q => wq q * rho q ^ 2)) in Hdiff.

  assert (Hext :
    sumN Q (fun q => wq q * (rho q / (1 - eps))) =
      sumN Q (fun q => (wq q * rho q) * / (1 - eps))).
  { apply sumN_ext.
    intros i Hi.
    unfold Rdiv.
    ring. }

  assert (Hrhs_sum :
    sumN Q (fun q => wq q * (rho q / (1 - eps))) = 1 / (1 - eps)).
  { rewrite Hext.
    rewrite sumN_scale_r.
    rewrite Hmean.
    unfold Rdiv.
    ring. }

  assert (Hexp :
    sumN Q (fun q => wq q * rho q ^ 2) <= 1 / (1 - eps)).
  { rewrite <- Hrhs_sum.
    lra. }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hpole.
  - exact Hposdiff.
  - exact HrhoL_pos.
  - exact HrhoL_le.
  - exact Hcanon.
  - exact Hpow.
  - exact Hmix_pos.
  - exact Hmix_le.
  - exact Hexp.
Qed.
