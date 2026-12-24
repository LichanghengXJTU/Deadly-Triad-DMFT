From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition Step01_gauss_shift (sigma r : R) : R :=
  (1 / sigma) * exp (- (r ^ 2 / (2 * sigma ^ 2))).

Definition Step01_zero_sources : nat -> Param3 :=
  fun _ => mkParam3 (fun _ : nat => 0) (fun _ : nat => 0) (fun _ : nat => 0).

Definition Step01_source_factor (L N M : nat) (J : nat -> Param3) (X : nat -> Param3) : R :=
  exp (sumN L (fun n : nat =>
    dot N (p_w (J n)) (p_w (X n)) +
    dot M (p_pi (J n)) (p_pi (X n)) +
    dot M (p_mu (J n)) (p_mu (X n)))).

Lemma Step01_dot_zero_left : forall (n : nat) (v : Vec),
  dot n (fun _ : nat => 0) v = 0.
Proof.
  intros n v.
  unfold dot.
  change (sumN n (fun j : nat => 0 * v j) = 0).
  rewrite sumN_scale_l.
  ring.
Qed.

Lemma Step01_source_factor_zero :
  forall (L N M : nat) (X : nat -> Param3),
    Step01_source_factor L N M Step01_zero_sources X = 1.
Proof.
  intros L N M X.
  unfold Step01_source_factor, Step01_zero_sources.
  change (exp (sumN L (fun n : nat =>
    dot N (fun _ : nat => 0) (p_w (X n)) +
    dot M (fun _ : nat => 0) (p_pi (X n)) +
    dot M (fun _ : nat => 0) (p_mu (X n)))) = 1).
  assert (Hterm : forall n : nat,
    dot N (fun _ : nat => 0) (p_w (X n)) +
    dot M (fun _ : nat => 0) (p_pi (X n)) +
    dot M (fun _ : nat => 0) (p_mu (X n)) = 0).
  { intro n.
    rewrite Step01_dot_zero_left.
    rewrite Step01_dot_zero_left.
    rewrite Step01_dot_zero_left.
    ring. }
  assert (Hsum : sumN L (fun n : nat =>
    dot N (fun _ : nat => 0) (p_w (X n)) +
    dot M (fun _ : nat => 0) (p_pi (X n)) +
    dot M (fun _ : nat => 0) (p_mu (X n))) = 0).
  { transitivity (sumN L (fun _ : nat => 0)).
    { apply sumN_ext. intros n _. apply Hterm. }
    { apply sumN_zero. } }
  rewrite Hsum.
  apply exp_0.
Qed.

Lemma Step01_gauss_ratio :
  forall (sig_pi sig_mu Rdev tau : R),
    0 < sig_pi -> 0 < sig_mu ->
    Step01_gauss_shift sig_pi Rdev / Step01_gauss_shift sig_mu (Rdev - tau) =
    (sig_mu / sig_pi) *
      exp (- (Rdev ^ 2 / (2 * sig_pi ^ 2)) +
           ((Rdev - tau) ^ 2 / (2 * sig_mu ^ 2))).
Proof.
  intros sig_pi sig_mu Rdev tau Hsp Hsm.
  unfold Step01_gauss_shift.
  set (A := Rdev ^ 2 / (2 * sig_pi ^ 2)).
  set (B := (Rdev - tau) ^ 2 / (2 * sig_mu ^ 2)).
  assert (Hexp : exp (- A + B) * exp (- B) = exp (- A)).
  { rewrite <- exp_plus.
    replace ((- A + B) + - B) with (- A) by ring.
    reflexivity. }
  rewrite <- Hexp.
  assert (Hinv_mu_pos : 0 < 1 / sig_mu).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    { lra. }
    { apply Rinv_0_lt_compat. exact Hsm. } }
  assert (Houter_nz : (1 / sig_mu) * exp (- B) <> 0).
  { apply Rgt_not_eq. apply Rmult_lt_0_compat.
    { exact Hinv_mu_pos. }
    { apply exp_pos. } }
  assert (HexpB_nz : exp (- B) <> 0).
  { apply Rgt_not_eq. apply exp_pos. }
  field; repeat split; try assumption; try lra; try nra;
    try (apply Rgt_not_eq; apply exp_pos);
    try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
         [exact Hinv_mu_pos | apply exp_pos]);
    try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
         [apply exp_pos | exact Hinv_mu_pos]).
Qed.

Theorem Step01_prior :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : Vec) (P_mu : nat -> nat -> R)
         (sig_pi sig_mu Rdev tau : R),
    E_val Omega E (fun _ => 1) = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    0 < sig_pi ->
    0 < sig_mu ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)
    /\ (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    /\ (E_val Omega E (fun omega =>
           Step01_source_factor L N M Step01_zero_sources (X_traj omega)) =
        E_val Omega E (fun _ => 1))
    /\ (E_val Omega E (fun _ => 1) = 1)
    /\ (Step01_gauss_shift sig_pi Rdev / Step01_gauss_shift sig_mu (Rdev - tau) =
        (sig_mu / sig_pi) *
          exp (- (Rdev ^ 2 / (2 * sig_pi ^ 2)) +
               ((Rdev - tau) ^ 2 / (2 * sig_mu ^ 2)))).
Proof.
  intros Omega E L N M S_cnt X_traj p_cur P_mu sig_pi sig_mu Rdev tau
         HE Hrow Hp1 Hsp Hsm.
  repeat match goal with |- _ /\ _ => split end.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrow).
  - transitivity (sumN S_cnt p_cur).
    { exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrow). }
    { exact Hp1. }
  - exact (@eq05_fgf_zero_source_normalization Omega E L N M X_traj).
  - apply (E_ext Omega E).
    intro omega.
    apply Step01_source_factor_zero.
  - exact HE.
  - exact (Step01_gauss_ratio sig_pi sig_mu Rdev tau Hsp Hsm).
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0228_ngq_step01_markov_trace_fgf :
  (forall {Omega : Type} (E : NormExpectation Omega)
         (L N M S_cnt : nat)
         (X_traj : Omega -> nat -> Param3)
         (p_cur : Vec) (P_mu : nat -> nat -> R)
         (sig_pi sig_mu Rdev tau : R),
    E_val Omega E (fun _ => 1) = 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    0 < sig_pi ->
    0 < sig_mu ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)
    /\ (FGF_Z E L N M X_traj zero_sources = mkC 1 0)
    /\ (E_val Omega E (fun omega =>
           Step01_source_factor L N M Step01_zero_sources (X_traj omega)) =
        E_val Omega E (fun _ => 1))
    /\ (E_val Omega E (fun _ => 1) = 1)
    /\ (Step01_gauss_shift sig_pi Rdev / Step01_gauss_shift sig_mu (Rdev - tau) =
        (sig_mu / sig_pi) *
          exp (- (Rdev ^ 2 / (2 * sig_pi ^ 2)) +
               ((Rdev - tau) ^ 2 / (2 * sig_mu ^ 2))))) /\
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
