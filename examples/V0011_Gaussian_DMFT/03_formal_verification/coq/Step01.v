From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0011_step01_fgf_and_rho_identity :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
          (X_traj : Omega -> nat -> Param3),
      FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
  (forall (m_pi m_mu sig_pi sig_mu xi : R),
      0 < sig_pi -> 0 < sig_mu ->
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
  (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
      (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur).
Proof.
  split.
  - intros Omega E L N M X_traj.
    exact (eq05_fgf_zero_source_normalization E L N M X_traj).
  - split.
    + intros m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu.
      transitivity (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi).
      * exact (proj1 (eq02_v0001_gaussian_importance_ratio
                        m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu)).
      * exact (proj2 (eq02_v0001_gaussian_importance_ratio
                        m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu)).
    + intros S_cnt p_cur P_mu Hmass.
      exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hmass).
Qed.
