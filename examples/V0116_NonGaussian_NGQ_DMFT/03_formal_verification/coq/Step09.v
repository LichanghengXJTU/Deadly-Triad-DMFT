From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step09_sumN_le : forall n (f g : nat -> R),
  (forall i, (i < n)%nat -> f i <= g i) -> sumN n f <= sumN n g.
Proof.
  induction n; intros f g H.
  - simpl. lra.
  - simpl.
    assert (Hrec : sumN n f <= sumN n g).
    { apply (IHn f g). intros i Hi. apply H. lia. }
    assert (Hn : f n <= g n).
    { apply H. lia. }
    lra.
Qed.

Theorem v0116_ngq_step09_compact_measure_pole_elimination
  (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
  (Q : nat) (wq a_q : nat -> R) :
  0 < eps ->
  eps < 1 ->
  0 < sig_pi ->
  0 < sig_mu0 ->
  sumN Q wq = 1 ->
  (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
  sumN Q
    (fun q : nat =>
       wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)) = 1 ->
  rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
    rho_mix_rational eps
      (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)) /\
  0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
  rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps) /\
  1 / (1 - eps) - rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
    eps /
      ((1 - eps) *
        ((1 - eps) *
           likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) +
         eps)) /\
  1 / (1 - (1 / 4)) = 4 / 3 /\
  sumN Q
    (fun q : nat =>
       wq q *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)) ^ 2)
    <= 1 / (1 - eps).
Proof.
  intros Heps0 Heps1 Hsigpi Hsigm0 Hsumw Hwnn Hmean.
  assert (Hone : 1 - eps <> 0) by (intro H; lra).
  assert (H43a :=
    eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 a Heps0 Heps1 Hsigpi Hsigm0).
  cbv zeta in H43a.
  destruct H43a as [Hrho_eq [Hrho_bounds [Hfour _]]].
  destruct Hrho_bounds as [Hrho_pos Hrho_le].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrho_eq.
  - exact Hrho_pos.
  - exact Hrho_le.
  - pose (L_ratio :=
        likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)).
    assert (HD : (1 - eps) * L_ratio + eps <> 0).
    { intro HD0.
      pose proof Hrho_pos as Hpos_copy.
      rewrite Hrho_eq in Hpos_copy.
      change (0 < rho_mix_rational eps L_ratio) in Hpos_copy.
      unfold rho_mix_rational in Hpos_copy.
      unfold Rdiv in Hpos_copy.
      rewrite HD0, Rinv_0, Rmult_0_r in Hpos_copy.
      lra. }
    assert (Hprod : (1 - eps) * ((1 - eps) * L_ratio + eps) <> 0).
    { intro Hz.
      apply Rmult_integral in Hz.
      destruct Hz as [Hz1 | Hz2].
      - lra.
      - apply HD; exact Hz2. }
    rewrite Hrho_eq.
    change (1 / (1 - eps) - rho_mix_rational eps L_ratio =
            eps / ((1 - eps) * ((1 - eps) * L_ratio + eps))).
    unfold rho_mix_rational.
    change (1 / (1 - eps) - L_ratio / ((1 - eps) * L_ratio + eps) =
            eps / ((1 - eps) * ((1 - eps) * L_ratio + eps))).
    field; try lra; try assumption.
  - exact Hfour.
  - assert (Hpoint : forall q : nat, (q < Q)%nat ->
        wq q *
          (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)) ^ 2 <=
        wq q *
          ((1 / (1 - eps)) *
            rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q))).
    { intros q Hq.
      pose proof
        (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
           eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)
           Heps0 Heps1 Hsigpi Hsigm0) as H43q.
      cbv zeta in H43q.
      destruct H43q as [_ [Hbounds _]].
      destruct Hbounds as [Hqpos Hqle].
      assert (Hsq :
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)) ^ 2 <=
        (1 / (1 - eps)) *
          rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)).
      { replace
          ((rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)) ^ 2)
          with
          (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q) *
           rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q))
          by (simpl; ring).
        apply Rmult_le_compat_r.
        - lra.
        - exact Hqle. }
      apply Rmult_le_compat_l.
      - exact (Hwnn q Hq).
      - exact Hsq. }
    assert (Hsum_le :=
      step09_sumN_le Q
        (fun q : nat =>
          wq q *
          (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)) ^ 2)
        (fun q : nat =>
          wq q *
          ((1 / (1 - eps)) *
            rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q)))
        Hpoint).
    assert (Hscale :
      sumN Q
        (fun q : nat =>
          wq q *
          ((1 / (1 - eps)) *
            rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q))) =
      (1 / (1 - eps)) *
      sumN Q
        (fun q : nat =>
          wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q))).
    { rewrite <- (sumN_scale_l Q (1 / (1 - eps))
         (fun q : nat =>
            wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_q q))).
      apply sumN_ext.
      intros q Hq.
      field; lra. }
    rewrite Hscale in Hsum_le.
    rewrite Hmean in Hsum_le.
    rewrite Rmult_1_r in Hsum_le.
    exact Hsum_le.
Qed.
