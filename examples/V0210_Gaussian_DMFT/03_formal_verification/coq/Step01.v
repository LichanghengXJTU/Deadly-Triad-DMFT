From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0210_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (m_pi m_mu sig_pi sig_mu xi : R),
    0 < sig_pi ->
    0 < sig_mu ->
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    (forall s : nat, (s < S_cnt)%nat -> sumN S_cnt (fun sp : nat => P_mu s sp) = 1) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
       rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
       rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (sumN S_cnt (fun sp : nat => sumN S_cnt (fun s : nat => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur).
Proof.
  intros Omega E L N M D4 X_traj S_cnt p_cur P_mu m_pi m_mu sig_pi sig_mu xi
         Hsig_pi Hsig_mu HE_norm HP.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq40_fgf4_zero_source_normalization.
  - destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsig_pi Hsig_mu) as [Hfc Hce].
    rewrite Hfc.
    exact Hce.
  - destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsig_pi Hsig_mu) as [Hfc Hce].
    exact Hce.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
Qed.
