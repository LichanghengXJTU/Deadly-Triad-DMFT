From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition Step01_source_factor (Jw Jpi Jmu w pi mu : R) : R :=
  exp (Jw * w + Jpi * pi + Jmu * mu).

Definition Step01_gauss_ratio_exp (R_val tau sig_mu sig_pi : R) : R :=
  (sig_mu / sig_pi) *
    exp (((-(R_val ^ 2)) / (2 * sig_pi ^ 2)) +
         (((R_val - tau) ^ 2) / (2 * sig_mu ^ 2))).

Definition Step01_gauss_ratio_split (R_val tau sig_mu sig_pi : R) : R :=
  (sig_mu / sig_pi) *
    (exp ((-(R_val ^ 2)) / (2 * sig_pi ^ 2)) *
     exp (((R_val - tau) ^ 2) / (2 * sig_mu ^ 2))).

Theorem Step01_prior :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (R_val tau sig_mu sig_pi Jw Jpi Jmu w pi mu : R),
    E_val Omega E (fun _ => 1) = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 /\
     Step01_source_factor 0 0 0 w pi mu = 1 /\
     Step01_gauss_ratio_exp R_val tau sig_mu sig_pi =
       Step01_gauss_ratio_split R_val tau sig_mu sig_pi).
Proof.
  intros Omega E L N M X_traj S_cnt p_cur P_mu
         R_val tau sig_mu sig_pi Jw Jpi Jmu w pi mu
         Hnorm Hrow Hp.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq05_fgf_zero_source_normalization.
  - rewrite <- Hp.
    apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hrow.
  - unfold Step01_source_factor.
    replace (0 * w + 0 * pi + 0 * mu) with 0 by ring.
    apply exp_0.
  - unfold Step01_gauss_ratio_exp, Step01_gauss_ratio_split.
    rewrite exp_plus.
    reflexivity.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0258_ngq_step01_markov_trace_fgf :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (R_val tau sig_mu sig_pi Jw Jpi Jmu w pi mu : R),
    E_val Omega E (fun _ => 1) = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 /\
     Step01_source_factor 0 0 0 w pi mu = 1 /\
     Step01_gauss_ratio_exp R_val tau sig_mu sig_pi =
       Step01_gauss_ratio_split R_val tau sig_mu sig_pi)) /\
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
