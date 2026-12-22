From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0127_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R) (Q : nat) (wq : nat -> R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       rho_mix_rational eps
         (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))) /\
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (eps = 1 / 4 -> 1 / (1 - eps) = 4 / 3) /\
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
     gauss_pdf m_pi sig_pi a /\
     mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
     (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a) /\
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2 <=
       (1 / (1 - eps)) ^ 2) /\
    (sumN Q
       (fun q => wq q *
         (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2)) <=
     (1 / (1 - eps)) ^ 2).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q wq
         Heps0 Heps1 Hsigpi Hsigmu0 Hsum Hw_nonneg.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps0 Heps1 Hsigpi Hsigmu0) as H43.
  cbv zeta in H43.
  destruct H43 as [HrhoEq [[HrhoPos HrhoLe] [Hfour Hmu]]].
  destruct Hmu as [HmuEq HmuIneq].

  set (L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0
                    (a - m_pi) (a - m_mu0)) in *.
  set (pi_val := gauss_pdf m_pi sig_pi a) in *.
  set (mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a) in *.
  set (rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) in *.

  assert (Hcanon : eps = 1 / 4 -> 1 / (1 - eps) = 4 / 3).
  { intros He. rewrite He. exact Hfour. }

  set (b := 1 / (1 - eps)) in *.

  assert (Hbpos : 0 < b).
  { unfold b, Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat; lra. }

  assert (Hrho_sq : rho_val ^ 2 <= b ^ 2) by nra.

  assert (Hweighted : sumN Q (fun q => wq q * rho_val ^ 2) <= b ^ 2).
  {
    assert (Hdiff :
      0 <= sumN Q (fun q => wq q * b ^ 2 - wq q * rho_val ^ 2)).
    {
      apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hw_nonneg q Hq) as Hq_nonneg.
      replace (wq q * b ^ 2 - wq q * rho_val ^ 2)
        with (wq q * (b ^ 2 - rho_val ^ 2)) by ring.
      apply Rmult_le_pos; lra.
    }
    rewrite sumN_minus in Hdiff.
    assert (Hwb : sumN Q (fun q => wq q * b ^ 2) = b ^ 2).
    { rewrite sumN_scale_r, Hsum; ring. }
    rewrite Hwb in Hdiff.
    lra.
  }

  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact HrhoEq.
  - exact HrhoPos.
  - exact HrhoLe.
  - exact Hfour.
  - exact Hcanon.
  - exact HmuEq.
  - exact HmuIneq.
  - exact Hrho_sq.
  - exact Hweighted.
Qed.
