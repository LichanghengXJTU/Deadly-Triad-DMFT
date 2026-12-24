From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem Step01_prior :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (sig_pi sig_mu Rval tau : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    (E_val Omega E (fun _ => 1) = 1 /\
     FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 /\
     (sig_mu / sig_pi) *
       exp (- (Rval ^ 2) / (2 * sig_pi ^ 2) +
            ((Rval - tau) ^ 2) / (2 * sig_mu ^ 2)) =
     (sig_mu / sig_pi) *
       exp (((sig_pi ^ 2 - sig_mu ^ 2) * Rval ^ 2 -
             2 * Rval * tau * sig_pi ^ 2 +
             tau ^ 2 * sig_pi ^ 2) /
            (2 * sig_pi ^ 2 * sig_mu ^ 2))).
Proof.
  intros Omega E L N M D4 X_traj S_cnt p_cur P_mu sig_pi sig_mu Rval tau HP Hp Hspi Hsmu.
  repeat match goal with |- _ /\ _ => split end.
  - exact (E_const Omega E 1).
  - exact (eq40_fgf4_zero_source_normalization E L N M D4 X_traj).
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
  - rewrite (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
    exact Hp.
  - f_equal.
    f_equal.
    assert (Hspi2 : sig_pi ^ 2 <> 0) by (intro H; apply Hspi; nra).
    assert (Hsmu2 : sig_mu ^ 2 <> 0) by (intro H; apply Hsmu; nra).
    assert (Hd1 : 2 * sig_pi ^ 2 <> 0) by (intro H; apply Hspi2; nra).
    assert (Hd2 : 2 * sig_mu ^ 2 <> 0) by (intro H; apply Hsmu2; nra).
    assert (Hd12 : 2 * sig_pi ^ 2 * sig_mu ^ 2 <> 0).
    { intro H.
      destruct (Rmult_integral (2 * sig_pi ^ 2) (sig_mu ^ 2) H) as [Hl | Hr].
      - apply Hd1; exact Hl.
      - apply Hsmu2; exact Hr. }
    field; repeat split; try assumption; try lra; try nra.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0238_ngq_step01_markov_trace_fgf :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (sig_pi sig_mu Rval tau : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    (E_val Omega E (fun _ => 1) = 1 /\
     FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 /\
     (sig_mu / sig_pi) *
       exp (- (Rval ^ 2) / (2 * sig_pi ^ 2) +
            ((Rval - tau) ^ 2) / (2 * sig_mu ^ 2)) =
     (sig_mu / sig_pi) *
       exp (((sig_pi ^ 2 - sig_mu ^ 2) * Rval ^ 2 -
             2 * Rval * tau * sig_pi ^ 2 +
             tau ^ 2 * sig_pi ^ 2) /
            (2 * sig_pi ^ 2 * sig_mu ^ 2)))) /\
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
