From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0210_step01_fgf_and_rho_identity :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
       rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi) /\
    (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
       rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur).
Proof.
  intros Omega E L N M D4 X_traj m_pi m_mu sig_pi sig_mu xi S_cnt p_cur P_mu Hsigpi Hsigmu Hmarkov.
  repeat match goal with |- ?A /\ ?B => split end.
  - apply eq40_fgf4_zero_source_normalization.
  - destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu) as [Hrho1 Hrho2].
    exact Hrho1.
  - destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu) as [Hrho1 Hrho2].
    exact Hrho2.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hmarkov).
Qed.
