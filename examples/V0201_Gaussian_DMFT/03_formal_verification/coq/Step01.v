From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0201_step01_fgf_and_rho_identity :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (m_pi m_mu sig_pi sig_mu xi : R),
    0 < sig_pi ->
    0 < sig_mu ->
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    (forall s, (s < S_cnt)%nat ->
       sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp =>
      sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur.
Proof.
  intros Omega E L N M S_cnt X_traj p_cur P_mu
         m_pi m_mu sig_pi sig_mu xi
         Hsigpi Hsigmu H_E_norm H_markov.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq05_fgf_zero_source_normalization (Omega := Omega)
             E L N M X_traj).
  - pose proof
      (eq02_v0001_gaussian_importance_ratio
         m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu)
      as [Hcompact Hexpanded].
    transitivity (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi).
    + exact Hcompact.
    + exact Hexpanded.
  - exact (v0032_eq00_markov_marginal_mass_conservation
             S_cnt p_cur P_mu H_markov).
Qed.
