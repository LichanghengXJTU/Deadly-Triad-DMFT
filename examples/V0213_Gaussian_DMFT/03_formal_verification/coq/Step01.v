From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0213_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (Hnorm : forall c : R, E_val Omega E (fun _ => c) = c)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (Hs_pi : 0 < sig_pi) (Hs_mu : 0 < sig_mu)
         (S_cnt : nat) (p_cur : Vec) (P_mu : Mat)
         (Hrow : forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1),
  (E_val Omega E (fun _ => (1 : R)) = 1) /\
  (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
  (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
     rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
  (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
     sumN S_cnt p_cur).
Proof.
  intros Omega E L N M D4 X_traj Hnorm
         m_pi m_mu sig_pi sig_mu xi Hs_pi Hs_mu
         S_cnt p_cur P_mu Hrow.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply Hnorm.
  - exact (eq40_fgf4_zero_source_normalization E L N M D4 X_traj).
  - destruct (eq02_v0001_gaussian_importance_ratio
                m_pi m_mu sig_pi sig_mu xi Hs_pi Hs_mu) as [H1 H2].
    exact (eq_trans H1 H2).
  - rewrite (sumN_comm S_cnt S_cnt
               (fun sp s => p_cur s * P_mu s sp)).
    apply sumN_ext.
    intros s Hs.
    transitivity (p_cur s * sumN S_cnt (fun sp => P_mu s sp)).
    + exact (sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)).
    + rewrite (Hrow s Hs).
      ring.
Qed.
