From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0121_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 : R)
         (a : nat -> R) (Q : nat) (wq : nat -> R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat ->
       let L_ratio :=
         likelihood_pi_over_mu0 sig_pi sig_mu0 (a q - m_pi) (a q - m_mu0) in
       let pi_val := gauss_pdf m_pi sig_pi (a q) in
       let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) in
       let rho_val :=
         rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q) in
       (rho_val = rho_mix_rational eps L_ratio) /\
       (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
       (1 / (1 - eps) - rho_val =
          eps / ((1 - eps) * ((1 - eps) * L_ratio + eps))) /\
       (mu_val * rho_val = pi_val /\
        mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (sumN Q (fun q =>
        wq q * (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) *
                ((rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2)))
      <= (1 / (1 - eps)) *
         sumN Q (fun q => wq q * gauss_pdf m_pi sig_pi (a q))) /\
    (sumN Q (fun q =>
        wq q * (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) *
                rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q)))
      = sumN Q (fun q => wq q * gauss_pdf m_pi sig_pi (a q))).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q wq
         Heps0 Heps1 Hsp Hsm Hw_nonneg Hw_sum.
  repeat match goal with |- _ /\ _ => split end.
  - intros q Hq.
    simpl.
    pose proof
      (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
         eps m_pi m_mu0 sig_pi sig_mu0 (a q)
         Heps0 Heps1 Hsp Hsm) as H43.
    simpl in H43.
    destruct H43 as (Hrho & Hbd & Hcan & Hprod).
    destruct Hbd as (Hpos & Hle).
    destruct Hprod as (Hmeq & Hmsq).
    repeat match goal with |- _ /\ _ => split end.
    + exact Hrho.
    + exact Hpos.
    + exact Hle.
    + rewrite Hrho.
      unfold rho_mix_rational.
      assert (H1 : 1 - eps <> 0) by (intro H1z; lra).
      assert (Hden :
        (1 - eps) *
          likelihood_pi_over_mu0 sig_pi sig_mu0
            (a q - m_pi) (a q - m_mu0) + eps <> 0).
      { intro Hz.
        assert (Hrho0 :
          rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q) = 0).
        { rewrite Hrho. unfold rho_mix_rational.
          rewrite Hz. unfold Rdiv. rewrite Rinv_0. ring. }
        lra. }
      assert (Hprod_nz :
        (1 - eps) *
          ((1 - eps) *
             likelihood_pi_over_mu0 sig_pi sig_mu0
               (a q - m_pi) (a q - m_mu0) + eps) <> 0).
      { intro Hz. apply Rmult_integral in Hz.
        destruct Hz as [Hz1 | Hz2].
        - apply H1. exact Hz1.
        - apply Hden. exact Hz2. }
      field; repeat split; try lra; try nra; try assumption.
    + exact Hmeq.
    + exact Hmsq.
  - pose proof
      (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
         eps m_pi m_mu0 sig_pi sig_mu0 (a 0%nat)
         Heps0 Heps1 Hsp Hsm) as H43.
    simpl in H43.
    destruct H43 as (_ & _ & Hcan & _).
    exact Hcan.
  - set (C := 1 / (1 - eps)).
    assert (Hle :
      forall q, (q < Q)%nat ->
        mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) *
          ((rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2)
        <= C * gauss_pdf m_pi sig_pi (a q)).
    { intros q Hq.
      pose proof
        (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
           eps m_pi m_mu0 sig_pi sig_mu0 (a q)
           Heps0 Heps1 Hsp Hsm) as H43.
      simpl in H43.
      destruct H43 as (_ & _ & _ & Hprod).
      destruct Hprod as (_ & Hmsq).
      exact Hmsq. }
    assert (Hdiff :
      0 <= sumN Q (fun q =>
        wq q * (C * gauss_pdf m_pi sig_pi (a q))
        - wq q * (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) *
                  ((rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2)))).
    { apply sumN_nonneg_base. intros q Hq.
      pose proof
        (Rmult_le_compat_l (wq q)
           (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) *
              ((rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2))
           (C * gauss_pdf m_pi sig_pi (a q))
           (Hw_nonneg q Hq) (Hle q Hq)) as Hmul.
      lra. }
    rewrite sumN_minus in Hdiff.
    assert (Hext :
      sumN Q (fun q => wq q * (C * gauss_pdf m_pi sig_pi (a q)))
      = sumN Q (fun q => (wq q * gauss_pdf m_pi sig_pi (a q)) * C)).
    { apply sumN_ext. intros q Hq. ring. }
    rewrite Hext in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    assert (Hcomm :
      sumN Q (fun q => wq q * gauss_pdf m_pi sig_pi (a q)) * C
      = C * sumN Q (fun q => wq q * gauss_pdf m_pi sig_pi (a q))) by ring.
    rewrite Hcomm in Hdiff.
    lra.
  - apply sumN_ext.
    intros q Hq.
    assert (Hmeq :
      mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a q) *
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a q)
      = gauss_pdf m_pi sig_pi (a q)).
    { pose proof
        (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
           eps m_pi m_mu0 sig_pi sig_mu0 (a q)
           Heps0 Heps1 Hsp Hsm) as H43.
      simpl in H43.
      destruct H43 as (_ & _ & _ & Hprod).
      destruct Hprod as (Hmeq & _).
      exact Hmeq. }
    rewrite Hmeq. reflexivity.
Qed.
