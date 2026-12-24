From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem Step01_prior :
  forall {Omega : Type} (E : NormExpectation Omega)
    (L N M : nat) (X_traj : Omega -> nat -> Param3)
    (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
    (sig_mu sig_pi tau xi : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (forall c : R, E_val Omega E (fun _ => c) = c) ->
    sig_mu <> 0 ->
    sig_pi <> 0 ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    /\ ((sig_mu / sig_pi) *
          exp (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)
               + (((tau + sig_mu * xi) - tau) ^ 2) / (2 * sig_mu ^ 2))
        =
        (sig_mu / sig_pi) *
          exp (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)
               + xi ^ 2 / 2)).
Proof.
  intros Omega E L N M X_traj S_cnt p_cur P_mu sig_mu sig_pi tau xi Hmass Hnorm Hmu_nz Hpi_nz.
  repeat match goal with |- _ /\ _ => split end.
  - apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hmass.
  - apply eq05_fgf_zero_source_normalization.
  - assert (Hsig_sq_nz : sig_mu ^ 2 <> 0).
    { intro Hs.
      assert (Hprod : sig_mu * sig_mu = 0).
      { replace (sig_mu * sig_mu) with (sig_mu ^ 2) by ring.
        exact Hs. }
      destruct (Rmult_integral _ _ Hprod) as [H0 | H0];
        exact (Hmu_nz H0). }
    assert (Hden_nz : 2 * sig_mu ^ 2 <> 0).
    { intro Hd.
      destruct (Rmult_integral _ _ Hd) as [H2 | Hsq].
      - lra.
      - exact (Hsig_sq_nz Hsq). }
    assert (Hexponent :
      (((tau + sig_mu * xi) - tau) ^ 2) / (2 * sig_mu ^ 2) = xi ^ 2 / 2).
    { replace ((tau + sig_mu * xi) - tau) with (sig_mu * xi) by ring.
      field; repeat split; try exact Hden_nz; try exact Hsig_sq_nz;
        try exact Hmu_nz; try lra; try nra. }
    rewrite Hexponent.
    reflexivity.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0231_ngq_step01_markov_trace_fgf :
  (forall {Omega : Type} (E : NormExpectation Omega)
    (L N M : nat) (X_traj : Omega -> nat -> Param3)
    (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
    (sig_mu sig_pi tau xi : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (forall c : R, E_val Omega E (fun _ => c) = c) ->
    sig_mu <> 0 ->
    sig_pi <> 0 ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    /\ ((sig_mu / sig_pi) *
          exp (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)
               + (((tau + sig_mu * xi) - tau) ^ 2) / (2 * sig_mu ^ 2))
        =
        (sig_mu / sig_pi) *
          exp (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)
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
