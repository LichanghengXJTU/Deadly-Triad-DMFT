From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0111_ngq_step01_markov_trace_fgf :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : Vec) (P_pi P_mu0 : nat -> nat -> R)
         (m_pi m_mu0 sig_pi sig_mu0 a : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (((forall s, (s < S_cnt)%nat ->
          sumN S_cnt (fun sp => P_mix_kernel (1 / 4) P_pi P_mu0 s sp) = 1) /\
       sumN S_cnt (fun sp =>
         sumN S_cnt (fun s => p_cur s * P_mix_kernel (1 / 4) P_pi P_mu0 s sp)) = 1) /\
      (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
       let pi_val := gauss_pdf m_pi sig_pi a in
       let mu_val := mu_mix_pdf (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a in
       let rho_val := rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a in
       (rho_val = rho_mix_rational (1 / 4) L_ratio) /\
       (0 < rho_val /\ rho_val <= 1 / (1 - (1 / 4))) /\
       (1 / (1 - (1 / 4)) = 4 / 3) /\
       (mu_val * rho_val = pi_val /\
        mu_val * (rho_val ^ 2) <= (1 / (1 - (1 / 4))) * pi_val))).
Proof.
  intros Omega E L N M X_traj S_cnt p_cur P_pi P_mu0
         m_pi m_mu0 sig_pi sig_mu0 a
         Hrow_pi Hrow_mu0 Hmass Hsigpi Hsigmu0.
  split.
  - exact (@eq05_fgf_zero_source_normalization Omega E L N M X_traj).
  - split.
    + destruct (eq44_dynamic_mixture_markov_kernel_mass_conservation
                  S_cnt (1 / 4) p_cur P_pi P_mu0 Hrow_pi Hrow_mu0 Hmass) as [Hrowmix Hmassmix].
      split.
      * exact Hrowmix.
      * exact Hmassmix.
    + assert (Heps_pos : 0 < 1 / 4) by lra.
      assert (Heps_lt : 1 / 4 < 1) by lra.
      exact (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
               (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
               Heps_pos Heps_lt Hsigpi Hsigmu0).
Qed.
