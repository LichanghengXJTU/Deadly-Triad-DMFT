From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0245_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (p_cur : Vec) (P_mu : Mat),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur.
Proof.
  intros Omega E L N M S_cnt X_traj m_pi m_mu sig_pi sig_mu xi p_cur P_mu HE Hsigpi Hsigmu Hrow.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq05_fgf_zero_source_normalization.
  - pose proof (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu) as [Hrho1 Hrho2].
    exact (eq_trans Hrho1 Hrho2).
  - rewrite (sumN_comm S_cnt S_cnt (fun i j => p_cur j * P_mu j i)).
    apply sumN_ext.
    intros j Hj.
    assert (Hsc : sumN S_cnt (fun i => p_cur j * P_mu j i) =
                 p_cur j * sumN S_cnt (fun sp => P_mu j sp)).
    { exact (sumN_scale_l S_cnt (p_cur j) (fun sp => P_mu j sp)). }
    rewrite Hsc.
    rewrite (Hrow j Hj).
    ring.
Qed.
