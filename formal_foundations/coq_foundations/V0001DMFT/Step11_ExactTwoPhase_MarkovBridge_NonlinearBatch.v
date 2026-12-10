(* ========================================================================= *)
(* Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.v                        *)
(* Unified Exact Extensions for High-Dimensional DMFT Across V0001-V0040:    *)
(*   1. Two-Phase Disjoint-Event Moment Subtraction & Absorbing Zero Norm    *)
(*   2. Two-Phase x S-State Conditional Law of Total Mean & Total Covariance *)
(*   3. Exact Nonlinear Batch-B Total Covariance Law (exact f* & gates)      *)
(*   4. Exact Intra-Batch B-Step Markov Forward-Backward Bridge Telescoping  *)
(*   5. 4-Sector Learned Emphatic Residual Second-Moment & Cross Identities  *)
(*   6. Exact Kesten Emphatic Trace Homogeneous Step & L2 Divergence Proof   *)
(* Compatible with Coq 8.20.1 (0 Admitted, 0 Custom Axioms).                 *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Exact Disjoint-Event Two-Phase Moment Subtraction (Zero vs Active)     *)
(* ------------------------------------------------------------------------- *)

Theorem eq33_two_phase_disjoint_event_moment_subtraction
  {Omega : Type} (E : NormExpectation Omega)
  (ind_zero Y_i Y_j : Omega -> R) :
  let ind_hit := fun w => 1 - ind_zero w in
  (E_val Omega E (fun w => ind_hit w * Y_i w) =
   E_val Omega E Y_i - E_val Omega E (fun w => ind_zero w * Y_i w))
  /\
  (E_val Omega E (fun w => ind_hit w * (Y_i w * Y_j w)) =
   E_val Omega E (fun w => Y_i w * Y_j w) - E_val Omega E (fun w => ind_zero w * (Y_i w * Y_j w)))
  /\
  ((forall w, ind_zero w * Y_i w = 0) ->
   E_val Omega E (fun w => ind_hit w * Y_i w) = E_val Omega E Y_i /\
   E_val Omega E (fun w => ind_hit w * (Y_i w * Y_j w)) = E_val Omega E (fun w => Y_i w * Y_j w)).
Proof.
  intro ind_hit.
  assert (H1 : E_val Omega E (fun w => ind_hit w * Y_i w) =
               E_val Omega E Y_i - E_val Omega E (fun w => ind_zero w * Y_i w)).
  { transitivity (1 * E_val Omega E Y_i + (-1) * E_val Omega E (fun w => ind_zero w * Y_i w)).
    - rewrite <- E_lin; apply E_ext; intro w; unfold ind_hit; ring.
    - ring. }
  assert (H2 : E_val Omega E (fun w => ind_hit w * (Y_i w * Y_j w)) =
               E_val Omega E (fun w => Y_i w * Y_j w) - E_val Omega E (fun w => ind_zero w * (Y_i w * Y_j w))).
  { transitivity (1 * E_val Omega E (fun w => Y_i w * Y_j w)
                  + (-1) * E_val Omega E (fun w => ind_zero w * (Y_i w * Y_j w))).
    - rewrite <- E_lin; apply E_ext; intro w; unfold ind_hit; ring.
    - ring. }
  split; [exact H1 | split; [exact H2 |]].
  intro Hvan; rewrite H1, H2.
  assert (Hz1 : E_val Omega E (fun w => ind_zero w * Y_i w) = 0).
  { transitivity (E_val Omega E (fun _ => 0));
      [apply E_ext; intro w; exact (Hvan w) | rewrite E_const; ring]. }
  assert (Hz2 : E_val Omega E (fun w => ind_zero w * (Y_i w * Y_j w)) = 0).
  { transitivity (E_val Omega E (fun _ => 0)).
    - apply E_ext; intro w.
      replace (ind_zero w * (Y_i w * Y_j w)) with ((ind_zero w * Y_i w) * Y_j w) by ring.
      rewrite (Hvan w); ring.
    - rewrite E_const; ring. }
  rewrite Hz1, Hz2; split; ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Two-Phase x S-State Conditional Law of Total Mean & Total Covariance   *)
(* ------------------------------------------------------------------------- *)

Theorem eq34_two_phase_state_conditional_total_covariance
  (S_cnt : nat) (p0 p1 : Vec)
  (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i k : nat) :
  sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
  sumN S_cnt (fun s =>
    p0 s * (W0 s i k + mu0 s i * mu0 s k) +
    p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
  sumN S_cnt (fun s =>
    p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
    p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))).
Proof.
  intros Hmass cbar.
  transitivity (
    sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k))
    - cbar k * sumN S_cnt (fun s => p0 s * mu0 s i + p1 s * mu1 s i)
    - cbar i * sumN S_cnt (fun s => p0 s * mu0 s k + p1 s * mu1 s k)
    + (cbar i * cbar k) * sumN S_cnt (fun s => p0 s + p1 s)).
  - rewrite Hmass; fold (cbar i) (cbar k); ring.
  - rewrite <- !sumN_scale_l, <- !sumN_minus, <- sumN_plus.
    apply sumN_ext; intros s _; ring.
Qed.

Theorem eq35_two_phase_absorbing_zero_norm_and_iid_split
  (S_cnt : nat) (p0_vec p1_vec nu1_vec : Vec)
  (p0_iid : R) (cbar1 : Vec) (Vc1 : Mat) (i k : nat) :
  let p1_iid := 1 - p0_iid in
  let cbar   := fun r => p1_iid * cbar1 r in
  let Vc     := fun r c => p1_iid * Vc1 r c + p0_iid * p1_iid * cbar1 r * cbar1 c in
  (sumN S_cnt (fun s => p0_vec s * 0 + p1_vec s * nu1_vec s) =
   sumN S_cnt (fun s => p1_vec s * nu1_vec s))
  /\
  (p1_iid * (Vc1 i k + cbar1 i * cbar1 k) - cbar i * cbar k = Vc i k).
Proof.
  cbv zeta; split.
  - apply sumN_ext; intros s _; ring.
  - ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Exact Nonlinear Batch-B Law of Total Covariance & Linear Reduction     *)
(* ------------------------------------------------------------------------- *)

Theorem eq36_nonlinear_batch_B_total_covariance_law
  (D B : nat) (Vc R_cb Q1_bar Eb1b1T Sigma_bb A_lin : Mat) (bbar : Vec) (i k : nat) :
  (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> Vc r s = Vc s r) ->
  let B_r := INR B in
  let bbT := mat_outer bbar bbar in
  Sigma_bb i k = Eb1b1T i k - bbT i k ->
  (* Part 1: Exact nonlinear step-covariance identity *)
  ((1 / B_r) * (Q1_bar i k - Eb1b1T i k) + Sigma_bb i k =
   (1 / B_r) * (Q1_bar i k - bbT i k) + ((B_r - 1) / B_r) * Sigma_bb i k)
  /\
  (* Part 2: Exact reduction to (I + A_lin) Vc (I + A_lin)^T + D_eff when b_1 is linear *)
  (R_cb i k = mat_mul D Vc (mat_trans A_lin) i k ->
   mat_trans R_cb i k = mat_trans (mat_mul D Vc (mat_trans A_lin)) i k ->
   Sigma_bb i k = mat_mul D (mat_mul D A_lin Vc) (mat_trans A_lin) i k ->
   let I_p_A := mat_add mat_id A_lin in
   let APA   := mat_mul D (mat_mul D A_lin Vc) (mat_trans A_lin) in
   let D_eff := fun r s => (1 / B_r) * (Q1_bar r s - bbT r s - APA r s) in
   Vc i k + R_cb i k + mat_trans R_cb i k
   + (1 / B_r) * (Q1_bar i k - bbT i k) + ((B_r - 1) / B_r) * Sigma_bb i k =
   mat_mul D (mat_mul D I_p_A Vc) (mat_trans I_p_A) i k + D_eff i k).
Proof.
  intros HB Hi Hk Hsym B_r bbT Hsig.
  assert (HBpos : 0 < B_r) by (unfold B_r; apply lt_0_INR; exact HB).
  split.
  - rewrite Hsig; field; lra.
  - intros HR1 HR2 HS2 I_p_A APA D_eff.
    rewrite HR1, HR2, HS2.
    destruct (eq30_macroscopic_noise_covariance_evolution_equivalence D B Vc A_lin Q1_bar bbar i k HB Hi Hk Hsym)
      as [Heq _].
    exact Heq.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Exact Intra-Batch B-Step Markov Forward-Backward Telescoping Identity  *)
(* ------------------------------------------------------------------------- *)

Fixpoint acc_prefix (k : nat) (h_step : nat -> Vec) (i : nat) : R :=
  match k with
  | O => 0
  | S m => acc_prefix m h_step i + h_step m i
  end.

Lemma acc_quadratic_telescope (B : nat) (h_step : nat -> Vec) (i j : nat) :
  acc_prefix B h_step i * acc_prefix B h_step j =
  sumN B (fun k =>
    acc_prefix k h_step i * h_step k j +
    h_step k i * acc_prefix k h_step j +
    h_step k i * h_step k j).
Proof.
  induction B as [|m IHm]; cbn [acc_prefix sumN]; [ring |].
  rewrite <- IHm; ring.
Qed.

Theorem eq37_markov_intra_batch_forward_backward_bridge_identity
  (B : nat) (c_start : Vec) (h_step : nat -> Vec) (i j : nat) :
  let C_B := acc_prefix B h_step in
  (c_start i + C_B i) * (c_start j + C_B j) =
  c_start i * c_start j
  + c_start i * C_B j + C_B i * c_start j
  + sumN B (fun k =>
      acc_prefix k h_step i * h_step k j +
      h_step k i * acc_prefix k h_step j +
      h_step k i * h_step k j).
Proof.
  cbv zeta; rewrite <- acc_quadratic_telescope; ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5. 4-Sector Learned Emphatic Residual Second-Moment & Cross Identities    *)
(* ------------------------------------------------------------------------- *)

Theorem eq38_learned_4sector_coupled_second_moment_expansion
  (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R) :
  sig_pi2 <> 0 ->
  let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
  let h_w   := eta_w * kc_v * rho * delta in
  let h_pi  := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
  let h_eta := eta_f * eps_f in
  (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2)))
  /\
  (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s))
  /\
  (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) *
                  (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s)).
Proof.
  intro Hsp2; cbv zeta; repeat split; [ring | ring | field; exact Hsp2].
Qed.

(* ------------------------------------------------------------------------- *)
(* 6. Exact Kesten Emphatic Trace Step & Behavior-A L2 Divergence Theorem    *)
(* ------------------------------------------------------------------------- *)

Theorem eq39_kesten_emphatic_trace_step_and_supercritical_l2
  (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R) :
  let F_next := i_t + gamma * rho * F in
  let c_next_i := c_i + u_i + v_i * F in
  let c_next_j := c_j + u_j + v_j * F in
  (* Part 1: Exact homogeneous second-moment step (Eq. 10b LHS = RHS) *)
  (F_next^2 = i_t^2 + 2 * gamma * i_t * rho * F + (gamma^2) * (rho^2) * (F^2))
  /\
  (c_next_i * F_next =
   (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * (F^2))
  /\
  (c_next_i * c_next_j =
   (c_i + u_i) * (c_j + u_j)
   + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F
   + (v_i * v_j) * (F^2))
  /\
  (* Part 2: Canonical Behavior-A Kesten L2 growth factor strictly > 1 for ALL tau *)
  (let g_canon := 199 / 200 in
   let sp_canon := 4 / 5 in
   let h_canon := 34 / 25 in
   let base_l2 := (g_canon^2) / (sp_canon * sqrt h_canon) in
   1 < base_l2 /\ 1 < base_l2 * exp ((tau^2) / h_canon)).
Proof.
  cbv zeta.
  repeat split; try ring.
  - (* Prove 1 < (199/200)^2 / ((4/5) * sqrt(34/25)) *)
    set (g2 := (199 / 200)^2).
    set (d  := (4 / 5) * sqrt (34 / 25)).
    assert (Hsh_pos : 0 < sqrt (34 / 25)) by (apply sqrt_lt_R0; lra).
    assert (Hd_pos : 0 < d) by (unfold d; lra).
    assert (Hd_sq : d * d = (16 / 25) * (34 / 25)).
    { unfold d.
      replace ((4 / 5 * sqrt (34 / 25)) * (4 / 5 * sqrt (34 / 25)))
         with ((16 / 25) * (sqrt (34 / 25) * sqrt (34 / 25))) by field.
      rewrite sqrt_sqrt by lra; reflexivity. }
    assert (Hcmp_sq : d * d < g2 * g2).
    { rewrite Hd_sq; unfold g2; lra. }
    assert (Hd_lt_g2 : d < g2).
    { unfold g2 in *; nra. }
    apply (Rmult_lt_reg_r d _ _ Hd_pos).
    replace (1 * d) with d by ring.
    replace (g2 / d * d) with g2 by (field; lra).
    exact Hd_lt_g2.
  - (* Prove 1 < base_l2 * exp(tau^2 / (34/25)) *)
    set (g2 := (199 / 200)^2).
    set (d  := (4 / 5) * sqrt (34 / 25)).
    assert (Hsh_pos : 0 < sqrt (34 / 25)) by (apply sqrt_lt_R0; lra).
    assert (Hd_pos : 0 < d) by (unfold d; lra).
    assert (Hd_sq : d * d = (16 / 25) * (34 / 25)).
    { unfold d.
      replace ((4 / 5 * sqrt (34 / 25)) * (4 / 5 * sqrt (34 / 25)))
         with ((16 / 25) * (sqrt (34 / 25) * sqrt (34 / 25))) by field.
      rewrite sqrt_sqrt by lra; reflexivity. }
    assert (Hcmp_sq : d * d < g2 * g2) by (rewrite Hd_sq; unfold g2; lra).
    assert (Hd_lt_g2 : d < g2) by (unfold g2 in *; nra).
    assert (Hbase : 1 < g2 / d).
    { apply (Rmult_lt_reg_r d _ _ Hd_pos).
      replace (1 * d) with d by ring.
      replace (g2 / d * d) with g2 by (field; lra).
      exact Hd_lt_g2. }
    assert (Hexp : 1 <= exp ((tau^2) / (34 / 25))).
    { assert (Hnn : 0 <= (tau^2) / (34 / 25)) by (apply Rmult_le_pos; [nra | lra]).
      destruct Hnn as [Hgt | Heq0].
      - left; replace 1 with (exp 0) by exact exp_0; apply exp_increasing; exact Hgt.
      - right; rewrite <- Heq0, exp_0; reflexivity. }
    nra.
Qed.
