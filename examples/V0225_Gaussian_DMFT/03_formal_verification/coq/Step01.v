From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0225_step01_fgf_and_rho_identity :
  forall (Omega : Type) (E : NormExpectation Omega)
    (L N M : nat) (X_traj : Omega -> nat -> Param3)
    (m_pi m_mu sig_pi sig_mu xi : R)
    (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi -> 0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur.
Proof.
  intros Omega E L N M X_traj m_pi m_mu sig_pi sig_mu xi S_cnt p_cur P_mu
         Hsigpi Hsigmu Hrow.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq05_fgf_zero_source_normalization.
  - pose proof (eq02_v0001_gaussian_importance_ratio
                  m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu) as Hratio.
    destruct Hratio as [Hc Hr].
    rewrite Hc, Hr.
    reflexivity.
  - rewrite sumN_comm.
    transitivity
      (sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp))).
    + apply sumN_ext.
      intros s Hs.
      rewrite sumN_scale_l.
      reflexivity.
    + transitivity (sumN S_cnt (fun s => p_cur s * 1)).
      * apply sumN_ext.
        intros s Hs.
        rewrite (Hrow s Hs).
        reflexivity.
      * rewrite sumN_scale_r, Rmult_1_r.
        reflexivity.
Qed.
