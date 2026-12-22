From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0119_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega)
    (L N M : nat) (X_traj : Omega -> nat -> Param3)
    (m_pi m_mu0 sig_pi sig_mu0 a : R)
    (S_cnt : nat) (p_cur : nat -> R) (P_pi P_mu0 : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    ((rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a =
      rho_mix_rational (1 / 4)
        (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)))
     /\
     ((0 < rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a) /\
      (rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a <=
       1 / (1 - (1 / 4)))))
    /\
    ((1 / (1 - (1 / 4)) = 4 / 3) /\
     ((forall s, (s < S_cnt)%nat ->
         sumN S_cnt (fun sp => P_mix_kernel (1 / 4) P_pi P_mu0 s sp) = 1) /\
      sumN S_cnt (fun sp =>
        sumN S_cnt (fun s => p_cur s * P_mix_kernel (1 / 4) P_pi P_mu0 s sp)) = 1)).
Proof.
  intros Omega E L N M X_traj m_pi m_mu0 sig_pi sig_mu0 a
         S_cnt p_cur P_pi P_mu0 Hsigpi Hsigmu HPpi HPmu Hpcur.
  assert (Heps0 : 0 < 1 / 4) by lra.
  assert (Heps1 : 1 / 4 < 1) by lra.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
                Heps0 Heps1 Hsigpi Hsigmu) as H43.
  cbv zeta in H43.
  destruct H43 as [Hrho [Hbound [Hceil _]]].
  repeat match goal with |- _ /\ _ => split end.
  - apply eq05_fgf_zero_source_normalization.
  - exact Hrho.
  - exact (proj1 Hbound).
  - exact (proj2 Hbound).
  - exact Hceil.
  - apply (proj1 (eq44_dynamic_mixture_markov_kernel_mass_conservation
                    S_cnt (1 / 4) p_cur P_pi P_mu0 HPpi HPmu Hpcur)).
  - apply (proj2 (eq44_dynamic_mixture_markov_kernel_mass_conservation
                    S_cnt (1 / 4) p_cur P_pi P_mu0 HPpi HPmu Hpcur)).
Qed.
