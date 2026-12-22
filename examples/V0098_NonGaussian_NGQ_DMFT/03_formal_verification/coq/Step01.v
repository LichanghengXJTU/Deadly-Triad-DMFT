From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0098_ngq_step01_markov_trace_fgf :
  forall (Omega : Type) (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (eps : R) (p_cur : Vec)
         (P_pi P_mu0 : nat -> nat -> R)
         (m_pi m_mu0 sig_pi sig_mu0 a : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (
      ((forall s, (s < S_cnt)%nat ->
          sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
       sumN S_cnt (fun sp =>
         sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1)
      /\
      (
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
         rho_mix_rational eps
           (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)))
        /\
        (
          ((0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) /\
           (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)))
          /\
          (
            (1 / (1 - (1 / 4)) = 4 / 3)
            /\
            (
              (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
               rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
               gauss_pdf m_pi sig_pi a)
              /\
              (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
               (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
               (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a)
            )
          )
        )
      )
    ).
Proof.
  intros Omega E L N M X_traj S_cnt eps p_cur P_pi P_mu0
         m_pi m_mu0 sig_pi sig_mu0 a
         Hpi Hmu Hsum Heps0 Heps1 Hs_pi Hs_mu.
  pose proof (@eq05_fgf_zero_source_normalization Omega E L N M X_traj) as H05.
  pose proof (eq44_dynamic_mixture_markov_kernel_mass_conservation
                S_cnt eps p_cur P_pi P_mu0 Hpi Hmu Hsum) as H44.
  destruct H44 as [H44_kernel H44_total].
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps0 Heps1 Hs_pi Hs_mu) as H43.
  simpl in H43.
  destruct H43 as [Hrho [[Hrho_pos Hrho_le] [Hconst [Hmu_eq Hmu_le]]]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact H05.
  - exact H44_kernel.
  - exact H44_total.
  - exact Hrho.
  - exact Hrho_pos.
  - exact Hrho_le.
  - exact Hconst.
  - exact Hmu_eq.
  - exact Hmu_le.
Qed.
