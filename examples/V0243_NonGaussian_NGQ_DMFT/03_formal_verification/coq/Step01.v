From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition step01_gauss_core (x mean sd : R) : R :=
  (1 / sd) * exp (- ((x - mean) ^ 2 / (2 * sd ^ 2))).

Theorem Step01_prior :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (a m_pi tau sig_mu sig_pi : R),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    (forall s : nat, (s < S_cnt)%nat ->
       sumN S_cnt (fun sp : nat => P_mu s sp) = 1) ->
    0 < sig_mu ->
    0 < sig_pi ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (sumN S_cnt (fun sp : nat =>
       sumN S_cnt (fun s : nat => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
    (step01_gauss_core a m_pi sig_pi /
     step01_gauss_core a (m_pi + tau) sig_mu =
     (sig_mu / sig_pi) *
       exp (- ((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
            ((a - m_pi - tau) ^ 2 / (2 * sig_mu ^ 2)))).
Proof.
  intros Omega E L N M S_cnt X_traj p_cur P_mu a m_pi tau sig_mu sig_pi
         HE_norm HP Hsig_mu Hsig_pi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq05_fgf_zero_source_normalization.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu HP).
  - unfold step01_gauss_core.
    replace (a - (m_pi + tau)) with (a - m_pi - tau) by ring.
    set (aa := (a - m_pi) ^ 2 / (2 * sig_pi ^ 2)).
    set (cc := (a - m_pi - tau) ^ 2 / (2 * sig_mu ^ 2)).
    assert (HexpC : exp cc * exp (- cc) = 1).
    { rewrite <- exp_plus.
      replace (cc + - cc) with 0 by ring.
      apply exp_0. }
    assert (HeC : exp (- cc) = / exp cc).
    { apply Rmult_eq_reg_l with (exp cc).
      - rewrite HexpC.
        symmetry.
        apply Rinv_r.
        apply Rgt_not_eq.
        apply exp_pos.
      - apply Rgt_not_eq.
        apply exp_pos. }
    rewrite HeC.
    rewrite exp_plus.
    assert (Hspi : sig_pi <> 0) by (apply Rgt_not_eq; lra).
    assert (Hsmu : sig_mu <> 0) by (apply Rgt_not_eq; lra).
    assert (Hcc : exp cc <> 0) by (apply Rgt_not_eq; apply exp_pos).
    field; repeat split; try assumption; try lra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply exp_pos).
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0243_ngq_step01_markov_trace_fgf :
  (forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (a m_pi tau sig_mu sig_pi : R),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    (forall s : nat, (s < S_cnt)%nat ->
       sumN S_cnt (fun sp : nat => P_mu s sp) = 1) ->
    0 < sig_mu ->
    0 < sig_pi ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (sumN S_cnt (fun sp : nat =>
       sumN S_cnt (fun s : nat => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
    (step01_gauss_core a m_pi sig_pi /
     step01_gauss_core a (m_pi + tau) sig_mu =
     (sig_mu / sig_pi) *
       exp (- ((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
            ((a - m_pi - tau) ^ 2 / (2 * sig_mu ^ 2))))) /\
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
