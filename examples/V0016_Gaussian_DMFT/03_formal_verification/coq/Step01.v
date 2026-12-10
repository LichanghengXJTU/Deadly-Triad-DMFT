From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0016_step01_fgf_and_rho_identity :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (sig_pi sig_mu xi : R),
    0 < sig_pi ->
    0 < sig_mu ->
    forall (m_pi m_mu : R)
           (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
      (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
      and (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
          (and (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
                  = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi)
               (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
                  = sumN S_cnt p_cur)).
Proof.
  intros Omega E L N M X_traj sig_pi sig_mu xi Hsigpi Hsigmu
         m_pi m_mu S_cnt p_cur P_mu Hmarg.
  repeat split.
  - exact (@eq05_fgf_zero_source_normalization Omega E L N M X_traj).
  - destruct (eq02_v0001_gaussian_importance_ratio
                m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu) as [Hrho1 Hrho2].
    rewrite Hrho1.
    exact Hrho2.
  - exact (v0032_eq00_markov_marginal_mass_conservation
             S_cnt p_cur P_mu Hmarg).
Qed.
