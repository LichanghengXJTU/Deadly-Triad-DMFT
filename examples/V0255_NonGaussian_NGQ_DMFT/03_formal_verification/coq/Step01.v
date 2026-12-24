From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem Step01_prior :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : Vec) (P_mu : Mat)
         (sigma_mu sigma_pi m_mu m_pi a_act : R)
         (HE_norm : E_val Omega E (fun _ => 1) = 1)
         (Hrow : forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1),
    FGF_Z E L N M X_traj zero_sources = mkC 1 0
    /\ sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur
    /\ ((sigma_mu / sigma_pi) *
          exp (- ((a_act - m_pi) * (a_act - m_pi)) / (2 * sigma_pi ^ 2) +
               ((((a_act - m_pi) - (m_mu - m_pi)) *
                 ((a_act - m_pi) - (m_mu - m_pi))) / (2 * sigma_mu ^ 2))))
       = ((sigma_mu / sigma_pi) *
            (exp (- ((a_act - m_pi) * (a_act - m_pi)) / (2 * sigma_pi ^ 2)) *
             exp ((((a_act - m_pi) - (m_mu - m_pi)) *
                   ((a_act - m_pi) - (m_mu - m_pi))) / (2 * sigma_mu ^ 2)))).
Proof.
  intros Omega E L N M X_traj S_cnt p_cur P_mu sigma_mu sigma_pi m_mu m_pi a_act HE_norm Hrow.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq05_fgf_zero_source_normalization Omega E L N M X_traj).
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrow).
  - rewrite exp_plus.
    reflexivity.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0255_ngq_step01_markov_trace_fgf :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : Vec) (P_mu : Mat)
         (sigma_mu sigma_pi m_mu m_pi a_act : R)
         (HE_norm : E_val Omega E (fun _ => 1) = 1)
         (Hrow : forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1),
    FGF_Z E L N M X_traj zero_sources = mkC 1 0
    /\ sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur
    /\ ((sigma_mu / sigma_pi) *
          exp (- ((a_act - m_pi) * (a_act - m_pi)) / (2 * sigma_pi ^ 2) +
               ((((a_act - m_pi) - (m_mu - m_pi)) *
                 ((a_act - m_pi) - (m_mu - m_pi))) / (2 * sigma_mu ^ 2))))
       = ((sigma_mu / sigma_pi) *
            (exp (- ((a_act - m_pi) * (a_act - m_pi)) / (2 * sigma_pi ^ 2)) *
             exp ((((a_act - m_pi) - (m_mu - m_pi)) *
                   ((a_act - m_pi) - (m_mu - m_pi))) / (2 * sigma_mu ^ 2))))) /\
  (forall (mPi mMu sPi sMu xi : R), 0 < sPi -> 0 < sMu ->
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi /\
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi).
Proof.
  split.
  - exact (@Step01_prior).
  - intros mPi mMu sPi sMu xi hPi hMu.
    exact (eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu).
Qed.
