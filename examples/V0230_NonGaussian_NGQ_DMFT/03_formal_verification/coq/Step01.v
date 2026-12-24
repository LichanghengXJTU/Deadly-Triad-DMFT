From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem Step01_prior :
  forall {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : nat)
    (X_traj : Omega -> nat -> Param3)
    (p_cur : nat -> R)
    (P_mu : nat -> nat -> R)
    (m_mu m_pi a sigma_mu sigma_pi tau Rdev xi : R),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    sumN S_cnt p_cur = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sigma_mu <> 0 ->
    sigma_pi <> 0 ->
    tau = m_mu - m_pi ->
    Rdev = a - m_pi ->
    Rdev = tau + sigma_mu * xi ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    /\ (re_part (FGF_Z E L N M X_traj zero_sources) = 1)
    /\ (im_part (FGF_Z E L N M X_traj zero_sources) = 0)
    /\ (E_val Omega E (fun _ : Omega => 1) = 1)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)
    /\ (sigma_mu / sigma_pi *
          exp (- (Rdev ^ 2) / (2 * sigma_pi ^ 2)
               + ((Rdev - tau) ^ 2) / (2 * sigma_mu ^ 2))
        = sigma_mu / sigma_pi *
          exp (- ((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
               + xi ^ 2 / 2)).
Proof.
  intros Omega E L N M S_cnt X_traj p_cur P_mu m_mu m_pi a sigma_mu sigma_pi tau Rdev xi
         Hnorm Hmass Hrows Hsm Hsp Htau HRdev Hrel.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq05_fgf_zero_source_normalization E L N M X_traj).
  - rewrite (eq05_fgf_zero_source_normalization E L N M X_traj).
    reflexivity.
  - rewrite (eq05_fgf_zero_source_normalization E L N M X_traj).
    reflexivity.
  - exact Hnorm.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrows).
  - transitivity (sumN S_cnt p_cur).
    + exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrows).
    + exact Hmass.
  - assert (Harg :
        - (Rdev ^ 2) / (2 * sigma_pi ^ 2)
        + ((Rdev - tau) ^ 2) / (2 * sigma_mu ^ 2)
        = - ((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
          + xi ^ 2 / 2).
    { rewrite Hrel.
      field; repeat split; try assumption; try lra; try nra. }
    rewrite Harg.
    reflexivity.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0230_ngq_step01_markov_trace_fgf :
  (forall {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : nat)
    (X_traj : Omega -> nat -> Param3)
    (p_cur : nat -> R)
    (P_mu : nat -> nat -> R)
    (m_mu m_pi a sigma_mu sigma_pi tau Rdev xi : R),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    sumN S_cnt p_cur = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sigma_mu <> 0 ->
    sigma_pi <> 0 ->
    tau = m_mu - m_pi ->
    Rdev = a - m_pi ->
    Rdev = tau + sigma_mu * xi ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    /\ (re_part (FGF_Z E L N M X_traj zero_sources) = 1)
    /\ (im_part (FGF_Z E L N M X_traj zero_sources) = 0)
    /\ (E_val Omega E (fun _ : Omega => 1) = 1)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)
    /\ (sigma_mu / sigma_pi *
          exp (- (Rdev ^ 2) / (2 * sigma_pi ^ 2)
               + ((Rdev - tau) ^ 2) / (2 * sigma_mu ^ 2))
        = sigma_mu / sigma_pi *
          exp (- ((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
               + xi ^ 2 / 2))) /\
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
