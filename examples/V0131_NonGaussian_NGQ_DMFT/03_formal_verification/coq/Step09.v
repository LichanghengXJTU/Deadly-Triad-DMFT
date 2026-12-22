From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0131_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (Qn : nat) (wq rho_q : nat -> R),
    0 < eps ->
    eps < 1 ->
    eps = 1 / 4 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    sumN Qn wq = 1 ->
    sumN Qn (fun q => wq q * rho_q q) = 1 ->
    (forall q, (q < Qn)%nat -> 0 <= wq q) ->
    (forall q, (q < Qn)%nat -> 0 <= rho_q q) ->
    (forall q, (q < Qn)%nat -> rho_q q <= 1 / (1 - eps)) ->
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val := gauss_pdf m_pi sig_pi a in
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
       (rho_val = rho_mix_rational eps L_ratio) /\
       (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
       (1 / (1 - (1 / 4)) = 4 / 3) /\
       (mu_val * rho_val = pi_val /\
        mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val))
    /\
    1 / (1 - eps) = 4 / 3
    /\
    sumN Qn (fun q => wq q * rho_q q) <= 4 / 3
    /\
    sumN Qn (fun q => wq q * (rho_q q ^ 2)) <= 4 / 3.
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Qn wq rho_q
         Heps_pos Heps_lt Heps_eq Hsig_pi Hsig_mu0
         Hwsum Hmean Hw_nn Hrho_nn Hrho_le.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
             eps m_pi m_mu0 sig_pi sig_mu0 a
             Heps_pos Heps_lt Hsig_pi Hsig_mu0).
  - rewrite Heps_eq. field; lra.
  - assert (Hub : 1 / (1 - eps) = 4 / 3).
    { rewrite Heps_eq. field; lra. }
    assert (Hdiff : 0 <= sumN Qn (fun q => wq q * (4 / 3) - wq q * rho_q q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hw_nn q Hq).
      specialize (Hrho_le q Hq).
      rewrite Hub in Hrho_le.
      replace (wq q * (4 / 3) - wq q * rho_q q)
        with (wq q * (4 / 3 - rho_q q))
        by (field; lra).
      apply Rmult_le_pos; [exact Hw_nn | lra]. }
    rewrite sumN_minus, sumN_scale_r, Hwsum in Hdiff.
    lra.
  - assert (Hub : 1 / (1 - eps) = 4 / 3).
    { rewrite Heps_eq. field; lra. }
    assert (Hdiff : 0 <= sumN Qn
      (fun q => wq q * ((4 / 3) * rho_q q) - wq q * (rho_q q ^ 2))).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hw_nn q Hq).
      specialize (Hrho_nn q Hq).
      specialize (Hrho_le q Hq).
      rewrite Hub in Hrho_le.
      assert (Hfac : 0 <= rho_q q * (4 / 3 - rho_q q)).
      { apply Rmult_le_pos; [exact Hrho_nn | lra]. }
      assert (Hprod : 0 <= wq q * (rho_q q * (4 / 3 - rho_q q))).
      { apply Rmult_le_pos; [exact Hw_nn | exact Hfac]. }
      replace (wq q * ((4 / 3) * rho_q q) - wq q * (rho_q q ^ 2))
        with (wq q * (rho_q q * (4 / 3 - rho_q q)))
        by (field; lra).
      exact Hprod. }
    rewrite sumN_minus in Hdiff.
    assert (Hfirst : sumN Qn (fun q => wq q * ((4 / 3) * rho_q q)) = 4 / 3).
    { replace (sumN Qn (fun q => wq q * ((4 / 3) * rho_q q)))
        with (sumN Qn (fun q => (wq q * rho_q q) * (4 / 3)))
        by (apply sumN_ext; intros q Hq; field; lra).
      rewrite sumN_scale_r, Hmean.
      field; lra. }
    rewrite Hfirst in Hdiff.
    lra.
Qed.
