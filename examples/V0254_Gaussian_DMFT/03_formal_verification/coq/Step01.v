From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0254_step01_fgf_and_rho_identity :
  forall {Omega : Type} (E : NormExpectation Omega),
    E_val Omega E (fun _ : Omega => (1 : R)) = (1 : R) ->
    forall (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
           (m_pi m_mu sig_pi sig_mu xi : R),
      0 < sig_pi -> 0 < sig_mu ->
      forall (S_cnt : nat) (p_cur : Vec) (P_mu : Mat),
        (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
        FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
          = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt p_cur /\
        (forall (K : nat -> Param4 -> NormExpectation Omega)
           (U : nat -> Param4 -> Omega -> Param4) (H : nat -> Param4 -> R),
          (forall x, H O x = 1) ->
          (forall k x, H (S k) x = E_val Omega (K k x)
             (fun w => dirac_eval (U k x w) (H k))) ->
          forall x, H L x = 1).
Proof.
  intros Omega E Hnorm L N M D4 X_traj m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu S_cnt p_cur P_mu Hrow.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq40_fgf4_zero_source_normalization Omega E L N M D4 X_traj).
  - destruct (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi Hsigpi Hsigmu) as [Hrho1 Hrho2].
    rewrite Hrho1.
    exact Hrho2.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrow).
  - intros K U H Hstart Hstep x.
    assert (Hu : forall k y, H k y = 1).
    { induction k as [|k IH].
      - exact Hstart.
      - intro y. rewrite Hstep.
        transitivity (E_val Omega (K k y) (fun _ => 1)).
        + apply E_ext. intro w. unfold dirac_eval. apply IH.
        + apply E_const. }
    exact (Hu L x).
Qed.
