From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0204_step01_fgf_and_rho_identity :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (Hnorm : E_val Omega E (fun _ => 1) = 1)
         (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (HP : forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (Hsig_pi : 0 < sig_pi) (Hsig_mu : 0 < sig_mu),
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur.
Proof.
  intros Omega E L N M S_cnt X_traj Hnorm p_cur P_mu HP m_pi m_mu sig_pi sig_mu xi Hsig_pi Hsig_mu.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq05_fgf_zero_source_normalization E L N M X_traj).
  - destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsig_pi Hsig_mu) as [Hrho1 Hrho2].
    rewrite Hrho1.
    exact Hrho2.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
Qed.
