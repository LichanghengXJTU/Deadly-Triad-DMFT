From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0116_ngq_step01_markov_trace_fgf :
  forall (Omega : Type) (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (eps : R) (p_cur : Vec)
         (P_pi P_mu0 : nat -> nat -> R)
         (m_pi m_mu0 sig_pi sig_mu0 a : R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    ((forall s, (s < S_cnt)%nat ->
         sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
     ((sumN S_cnt (fun sp =>
          sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1) /\
      (let L_ratio :=
         likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
       let pi_val := gauss_pdf m_pi sig_pi a in
       let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
       let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
       (rho_val = rho_mix_rational eps L_ratio) /\
       (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
       (1 / (1 - (1 / 4)) = 4 / 3) /\
       (mu_val * rho_val = pi_val /\
        mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)))).
Proof.
  intros Omega E L N M X_traj S_cnt eps p_cur P_pi P_mu0
         m_pi m_mu0 sig_pi sig_mu0 a
         Heps_pos Heps_lt Hsig_pi Hsig_mu0 Hppi Hpmu Hpcur.
  pose proof (@eq05_fgf_zero_source_normalization Omega E L N M X_traj) as Hfgf.
  destruct (eq44_dynamic_mixture_markov_kernel_mass_conservation
              S_cnt eps p_cur P_pi P_mu0 Hppi Hpmu Hpcur) as [H44_1 H44_2].
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
              eps m_pi m_mu0 sig_pi sig_mu0 a
              Heps_pos Heps_lt Hsig_pi Hsig_mu0) as H43.
  split.
  - exact Hfgf.
  - split.
    + exact H44_1.
    + split.
      * exact H44_2.
      * exact H43.
Qed.
