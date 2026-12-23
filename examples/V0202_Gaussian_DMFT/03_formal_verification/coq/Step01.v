From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0202_step01_fgf_and_rho_identity :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M D4 : nat)
          (X_traj : Omega -> nat -> Param4),
     FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0)
  /\
  (forall (m_pi m_mu sig_pi sig_mu xi : R),
     0 < sig_pi -> 0 < sig_mu ->
     rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
     rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi)
  /\
  (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
     sumN S_cnt p_cur).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Omega E L N M D4 X_traj.
    exact (eq40_fgf4_zero_source_normalization E L N M D4 X_traj).
  - intros m_pi m_mu sig_pi sig_mu xi Hpi Hmu.
    destruct (eq02_v0001_gaussian_importance_ratio
                m_pi m_mu sig_pi sig_mu xi Hpi Hmu) as [H1 H2].
    transitivity (rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi).
    + exact H1.
    + exact H2.
  - intros S_cnt p_cur P_mu HP.
    rewrite (sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)).
    apply sumN_ext; intros s Hs.
    rewrite (sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)).
    rewrite (HP s Hs).
    ring.
Qed.
