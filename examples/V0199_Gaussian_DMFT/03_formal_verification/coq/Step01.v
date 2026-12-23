From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0199_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3),
    (0 < N)%nat -> (0 < M)%nat ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    (forall m_pi m_mu sig_pi sig_mu xi,
       0 < sig_pi -> 0 < sig_mu ->
       rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
         rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (forall S_cnt p_cur P_mu,
       (forall s, (s < S_cnt)%nat ->
          sumN S_cnt (fun sp => P_mu s sp) = 1) ->
       sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
         sumN S_cnt p_cur).
Proof.
  intros Omega E L N M X_traj HN HM.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq05_fgf_zero_source_normalization.
    all: try assumption; try (apply (E_const Omega E 1)); try reflexivity; try nra; try lra.
  - intros m_pi m_mu sig_pi sig_mu xi Hpi Hmu.
    destruct (eq02_v0001_gaussian_importance_ratio
                m_pi m_mu sig_pi sig_mu xi Hpi Hmu) as [Hcompact Hexpanded].
    rewrite Hcompact.
    exact Hexpanded.
  - intros S_cnt p_cur P_mu Hmass.
    exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hmass).
Qed.
