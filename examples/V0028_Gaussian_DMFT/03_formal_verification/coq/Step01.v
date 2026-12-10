From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0028_step01_fgf_and_rho_identity :
  and
    (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
            (X_traj : Omega -> nat -> Param3),
        FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    (and
       (forall (m_pi m_mu sig_pi sig_mu xi : R),
          0 < sig_pi -> 0 < sig_mu ->
          rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi)
       (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
          (forall s : nat, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur)).
Proof.
  repeat split.
  - intros.
    apply eq05_fgf_zero_source_normalization.
  - intros m_pi m_mu sig_pi sig_mu xi Hs_pi Hs_mu.
    destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hs_pi Hs_mu) as [Hrho Hcompact].
    transitivity (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi).
    + exact Hrho.
    + exact Hcompact.
  - intros S_cnt p_cur P_mu Hmass.
    apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hmass.
Qed.
