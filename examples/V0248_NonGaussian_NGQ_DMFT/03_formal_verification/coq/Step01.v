From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition step01_rho (sig_mu sig_pi R_obs tau : R) : R :=
  (sig_mu / sig_pi) *
    exp ((- (R_obs ^ 2)) / (2 * sig_pi ^ 2) +
         ((R_obs - tau) ^ 2) / (2 * sig_mu ^ 2)).

Theorem Step01_prior :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (sig_mu sig_pi R_obs tau : R),
    E_val Omega E (fun _ => 1) = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (FGF_Z E L N M X_traj zero_sources =
       mkC (E_val Omega E (fun _ => 1)) 0) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) /\
    (step01_rho sig_mu sig_pi R_obs tau =
       (sig_mu / sig_pi) *
         (exp ((- (R_obs ^ 2)) / (2 * sig_pi ^ 2)) *
          exp (((R_obs - tau) ^ 2) / (2 * sig_mu ^ 2)))).
Proof.
  intros Omega E L N M S_cnt X_traj p_cur P_mu sig_mu sig_pi R_obs tau HE HP Hp.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq05_fgf_zero_source_normalization E L N M X_traj).
  - rewrite (eq05_fgf_zero_source_normalization E L N M X_traj).
    rewrite HE.
    reflexivity.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
  - rewrite <- Hp.
    exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
  - unfold step01_rho.
    rewrite exp_plus.
    reflexivity.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0248_ngq_step01_markov_trace_fgf :
  (forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (sig_mu sig_pi R_obs tau : R),
    E_val Omega E (fun _ => 1) = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (FGF_Z E L N M X_traj zero_sources =
       mkC (E_val Omega E (fun _ => 1)) 0) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) /\
    (step01_rho sig_mu sig_pi R_obs tau =
       (sig_mu / sig_pi) *
         (exp ((- (R_obs ^ 2)) / (2 * sig_pi ^ 2)) *
          exp (((R_obs - tau) ^ 2) / (2 * sig_mu ^ 2))))) /\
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
