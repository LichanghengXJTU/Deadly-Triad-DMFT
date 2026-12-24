From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0235_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    E_val Omega E (fun _ => 1) = 1 ->
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
       rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur).
Proof.
  intros Omega E L N M D4 X_traj m_pi m_mu sig_pi sig_mu xi
         S_cnt p_cur P_mu Hnorm Hsig_pi Hsig_mu HP.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq40_fgf4_zero_source_normalization Omega E L N M D4 X_traj).
  - destruct (eq02_v0001_gaussian_importance_ratio
                m_pi m_mu sig_pi sig_mu xi Hsig_pi Hsig_mu)
      as [Hrho_compact Hrho_expanded].
    transitivity (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi).
    + exact Hrho_compact.
    + exact Hrho_expanded.
  - exact (v0032_eq00_markov_marginal_mass_conservation
             S_cnt p_cur P_mu HP).
Qed.
