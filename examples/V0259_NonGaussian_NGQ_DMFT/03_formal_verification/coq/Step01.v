From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition Step01_rhoD (sig_mu sig_pi Rdiff tau : R) : R :=
  (sig_mu / sig_pi) *
  exp (- (Rdiff ^ 2 / (2 * sig_pi ^ 2)) +
       ((Rdiff - tau) ^ 2 / (2 * sig_mu ^ 2))).

Definition Step01_rhoD_factor (sig_mu sig_pi Rdiff tau : R) : R :=
  (sig_mu / sig_pi) *
  (exp (- (Rdiff ^ 2 / (2 * sig_pi ^ 2))) *
   exp ((Rdiff - tau) ^ 2 / (2 * sig_mu ^ 2))).

Theorem Step01_prior :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (Hnorm : E_val Omega E (fun _ => 1) = 1)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (Hrow : forall s, (s < S_cnt)%nat ->
                   sumN S_cnt (fun sp => P_mu s sp) = 1)
         (sig_mu sig_pi Rdiff tau : R),
      (E_val Omega E (fun _ => exp 0) = 1)
      /\ (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0)
      /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur)
      /\ (Step01_rhoD sig_mu sig_pi Rdiff tau =
          Step01_rhoD_factor sig_mu sig_pi Rdiff tau).
Proof.
  intros Omega E L N M D4 X_traj Hnorm S_cnt p_cur P_mu Hrow
         sig_mu sig_pi Rdiff tau.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite <- Hnorm.
    apply (E_ext Omega E).
    intro w.
    apply exp_0.
  - apply eq40_fgf4_zero_source_normalization.
  - apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hrow.
  - unfold Step01_rhoD, Step01_rhoD_factor.
    rewrite exp_plus.
    reflexivity.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0259_ngq_step01_markov_trace_fgf :
  (forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (Hnorm : E_val Omega E (fun _ => 1) = 1)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (Hrow : forall s, (s < S_cnt)%nat ->
                   sumN S_cnt (fun sp => P_mu s sp) = 1)
         (sig_mu sig_pi Rdiff tau : R),
      (E_val Omega E (fun _ => exp 0) = 1)
      /\ (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0)
      /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur)
      /\ (Step01_rhoD sig_mu sig_pi Rdiff tau =
          Step01_rhoD_factor sig_mu sig_pi Rdiff tau)) /\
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
