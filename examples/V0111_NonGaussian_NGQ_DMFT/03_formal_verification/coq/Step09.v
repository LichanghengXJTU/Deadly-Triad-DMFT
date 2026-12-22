From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0111_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (Q : nat) (wq rhoq : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    eps = 1 / 4 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 < wq q) ->
    (forall q, (q < Q)%nat -> 0 < rhoq q /\ rhoq q <= 1 / (1 - eps)) ->
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      rho_mix_rational eps
        (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)) /\
    0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps) /\
    1 / (1 - (1 / 4)) = 4 / 3 /\
    sumN Q (fun q => wq q * rhoq q) <= 4 / 3 /\
    sumN Q (fun q => wq q * (rhoq q) ^ 2) <= (4 / 3) ^ 2.
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q wq rhoq
         Heps0 Heps1 Hsigpi Hsigmu HepsEq Hsum Hwpos Hrho.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps0 Heps1 Hsigpi Hsigmu) as H43.
  cbv zeta in H43.
  destruct H43 as [HrhoEq [HrhoBnd [Hconst HmuPart]]].
  destruct HrhoBnd as [HrhoPos HrhoLe].
  pose (C := 4 / 3).
  assert (HCb : 1 / (1 - eps) = C).
  { unfold C. rewrite HepsEq. exact Hconst. }
  assert (Hrhoq_le_C : forall q, (q < Q)%nat -> rhoq q <= C).
  { intros q Hq. destruct (Hrho q Hq) as [_ Hqle].
    rewrite <- HCb. exact Hqle. }
  repeat match goal with |- _ /\ _ => split end.
  - exact HrhoEq.
  - exact HrhoPos.
  - exact HrhoLe.
  - exact Hconst.
  - assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * rhoq q)).
    { apply sumN_nonneg_base; intros q Hq.
      assert (Hwq : 0 <= wq q) by (specialize (Hwpos q Hq); lra).
      assert (Hle : rhoq q <= C) by (apply Hrhoq_le_C; exact Hq).
      assert (Hmul : wq q * rhoq q <= wq q * C)
        by (apply Rmult_le_compat_l; assumption).
      lra. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    assert (Hlin : sumN Q (fun q => wq q * rhoq q) <= C) by lra.
    unfold C in Hlin. exact Hlin.
  - assert (Hdiff2 : 0 <= sumN Q (fun q => wq q * (C ^ 2) - wq q * (rhoq q) ^ 2)).
    { apply sumN_nonneg_base; intros q Hq.
      destruct (Hrho q Hq) as [Hqpos Hqle].
      assert (HqleC : rhoq q <= C) by (apply Hrhoq_le_C; exact Hq).
      assert (Hwq : 0 <= wq q) by (specialize (Hwpos q Hq); lra).
      assert (Hsq : (rhoq q) ^ 2 <= C ^ 2).
      { replace ((rhoq q) ^ 2) with (rhoq q * rhoq q) by ring.
        replace (C ^ 2) with (C * C) by ring.
        apply Rmult_le_compat; lra. }
      assert (Hmul : wq q * (rhoq q) ^ 2 <= wq q * C ^ 2)
        by (apply Rmult_le_compat_l; assumption).
      lra. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff2.
    assert (Hquad : sumN Q (fun q => wq q * (rhoq q) ^ 2) <= C ^ 2) by lra.
    unfold C in Hquad. exact Hquad.
Qed.
