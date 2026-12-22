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

(* ------------------------------------------------------------------------- *)
(* 7. Multi-Sector Parameter Records (Param4, Param5), FGF, Fourier & HST    *)
(* ------------------------------------------------------------------------- *)

Record Param4 := mkParam4 {
  p4_w   : Vec;
  p4_pi  : Vec;
  p4_mu  : Vec;
  p4_aux : Vec
}.

Record Param5 := mkParam5 {
  p5_w   : Vec;
  p5_pi  : Vec;
  p5_mu  : Vec;
  p5_y   : Vec;
  p5_eta : Vec
}.

Definition dot4 (N M D4 : nat) (X Y : Param4) : R :=
  dot N (p4_w X) (p4_w Y) +
  dot M (p4_pi X) (p4_pi Y) +
  dot M (p4_mu X) (p4_mu Y) +
  dot D4 (p4_aux X) (p4_aux Y).

Definition dot5 (N M : nat) (X Y : Param5) : R :=
  dot N (p5_w X) (p5_w Y) +
  dot M (p5_pi X) (p5_pi Y) +
  dot M (p5_mu X) (p5_mu Y) +
  dot N (p5_y X) (p5_y Y) +
  dot M (p5_eta X) (p5_eta Y).

Definition path_source_phase4 (L N M D4 : nat) (J : nat -> Param4) (X_path : nat -> Param4) : R :=
  sumN (S L) (fun n => dot4 N M D4 (J n) (X_path n)).

Definition FGF_Z4 {Omega : Type} (E : NormExpectation Omega)
                  (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
                  (J : nat -> Param4) : ComplexVal :=
  mkC (E_val Omega E (fun w => cos (path_source_phase4 L N M D4 J (X_traj w))))
      (E_val Omega E (fun w => sin (path_source_phase4 L N M D4 J (X_traj w)))).

Definition zero_sources4 : nat -> Param4 :=
  fun _ => {| p4_w := fun _ => 0; p4_pi := fun _ => 0; p4_mu := fun _ => 0; p4_aux := fun _ => 0 |}.

Theorem eq40_fgf4_zero_source_normalization
  {Omega : Type} (E : NormExpectation Omega)
  (L N M D4 : nat) (X_traj : Omega -> nat -> Param4) :
  FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0.
Proof.
  unfold FGF_Z4.
  assert (Hphase0 : forall w, path_source_phase4 L N M D4 zero_sources4 (X_traj w) = 0).
  { intro w; unfold path_source_phase4, dot4, zero_sources4; cbn [p4_w p4_pi p4_mu p4_aux].
    transitivity (sumN (S L) (fun _ => 0));
      [apply sumN_ext; intros n _; rewrite !dot_zero_l; ring | apply sumN_zero]. }
  f_equal.
  - transitivity (E_val Omega E (fun _ => 1));
      [apply E_ext; intro w; rewrite Hphase0, cos_0; reflexivity | apply E_const].
  - transitivity (E_val Omega E (fun _ => 0));
      [apply E_ext; intro w; rewrite Hphase0, sin_0; reflexivity | apply E_const].
Qed.

Definition path_source_phase5 (L N M : nat) (J : nat -> Param5) (X_path : nat -> Param5) : R :=
  sumN (S L) (fun n => dot5 N M (J n) (X_path n)).

Definition FGF_Z5 {Omega : Type} (E : NormExpectation Omega)
                  (L N M : nat) (X_traj : Omega -> nat -> Param5)
                  (J : nat -> Param5) : ComplexVal :=
  mkC (E_val Omega E (fun w => cos (path_source_phase5 L N M J (X_traj w))))
      (E_val Omega E (fun w => sin (path_source_phase5 L N M J (X_traj w)))).

Definition zero_sources5 : nat -> Param5 :=
  fun _ => {| p5_w := fun _ => 0; p5_pi := fun _ => 0; p5_mu := fun _ => 0;
              p5_y := fun _ => 0; p5_eta := fun _ => 0 |}.

Theorem eq40b_fgf5_zero_source_normalization
  {Omega : Type} (E : NormExpectation Omega)
  (L N M : nat) (X_traj : Omega -> nat -> Param5) :
  FGF_Z5 E L N M X_traj zero_sources5 = mkC 1 0.
Proof.
  unfold FGF_Z5.
  assert (Hphase0 : forall w, path_source_phase5 L N M zero_sources5 (X_traj w) = 0).
  { intro w; unfold path_source_phase5, dot5, zero_sources5; cbn [p5_w p5_pi p5_mu p5_y p5_eta].
    transitivity (sumN (S L) (fun _ => 0));
      [apply sumN_ext; intros n _; rewrite !dot_zero_l; ring | apply sumN_zero]. }
  f_equal.
  - transitivity (E_val Omega E (fun _ => 1));
      [apply E_ext; intro w; rewrite Hphase0, cos_0; reflexivity | apply E_const].
  - transitivity (E_val Omega E (fun _ => 0));
      [apply E_ext; intro w; rewrite Hphase0, sin_0; reflexivity | apply E_const].
Qed.

Definition param4_head3 (X : Param4) : Param3 :=
  {| p_w := p4_w X; p_pi := p4_pi X; p_mu := p4_mu X |}.

Definition curr_aux4 (D4 : nat) (c4 : R) (Xn Xhat : Param4) (F4_b fhat4_b : nat -> R) (b : nat) : Vec :=
  fun j => - c4 * F4_b b * p4_aux Xhat j - (/ sqrt (INR D4)) * fhat4_b b * p4_aux Xn j.

Definition S_fourier_4sec_step_LHS
  (N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
  (phi psi feat4 : nat -> Vec) (w_R : Vec)
  (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB)
  (F4_b fl4_b fhat4_b : nat -> R) (s_of s_next_of s4_of : nat -> nat) : R :=
  S_fourier_step_LHS N M B gamma b_mu cw cpi cmu phi psi w_R
    (param4_head3 Xn) (param4_head3 Xnext) (param4_head3 Xhat) (param4_head3 J_n)
    aux s_of s_next_of
  + dot D4 (p4_aux J_n) (p4_aux Xn)
  + dot D4 (p4_aux Xhat)
      (fun j => p4_aux Xnext j - p4_aux Xn j - c4 * sumN B (fun b => F4_b b * feat4 (s4_of b) j))
  + sumN B (fun b =>
      fhat4_b b * (fl4_b b - (b_aux4 + / sqrt (INR D4) * dot D4 (p4_aux Xn) (feat4 (s4_of b))))).

Definition S_kin_4sec_step
  (N M D4 B : nat) (b_mu b_aux4 : R)
  (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB)
  (fl4_b fhat4_b : nat -> R) : R :=
  S_kin_src_aux_step N M B b_mu
    (param4_head3 Xn) (param4_head3 Xnext) (param4_head3 Xhat) (param4_head3 J_n) aux
  + dot D4 (p4_aux J_n) (p4_aux Xn)
  + dot D4 (p4_aux Xhat) (fun j => p4_aux Xnext j - p4_aux Xn j)
  + sumN B (fun b => fhat4_b b * (fl4_b b - b_aux4)).

Definition S_feature_4sec_step
  (N M D4 B : nat) (gamma cw cpi cmu c4 : R)
  (phi psi feat4 : nat -> Vec) (w_R : Vec)
  (Xn Xhat : Param4) (aux : AuxFieldsB)
  (F4_b fhat4_b : nat -> R) (s_of s_next_of s4_of : nat -> nat) : R :=
  S_feature_linear_step N M B gamma cw cpi cmu phi psi w_R
    (param4_head3 Xn) (param4_head3 Xhat) aux s_of s_next_of
  + sumN B (fun b => dot D4 (curr_aux4 D4 c4 Xn Xhat F4_b fhat4_b b) (feat4 (s4_of b))).

Theorem eq41_multi_iteration_fourier_4sec_split
  (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
  (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
  (X_path Xhat_path J_path : nat -> Param4)
  (aux_path : nat -> AuxFieldsB)
  (F4_path fl4_path fhat4_path : nat -> nat -> R)
  (s_of s_next_of s4_of : nat -> nat -> nat) :
  sumN L (fun n =>
    S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
      (phi n) (psi n) (feat4 n) w_R
      (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
      (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
  sumN L (fun n =>
    S_kin_4sec_step N M D4 B b_mu b_aux4
      (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
      (fl4_path n) (fhat4_path n)) +
  sumN L (fun n =>
    S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
      (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n)
      (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)).
Proof.
  rewrite <- sumN_plus.
  apply sumN_ext; intros n _.
  unfold S_fourier_4sec_step_LHS, S_kin_4sec_step, S_feature_4sec_step.
  rewrite eq07_fourier_exponent_kin_constr_upd_split.
  replace (fun j : nat => p4_aux (X_path (S n)) j - p4_aux (X_path n) j
             - c4 * sumN B (fun b : nat => F4_path n b * feat4 n (s4_of n b) j))
     with (fun j : nat => (p4_aux (X_path (S n)) j - p4_aux (X_path n) j)
             + ((- c4) * sumN B (fun b : nat => F4_path n b * feat4 n (s4_of n b) j)))
    by (apply functional_extensionality; intro; ring).
  rewrite dot_add_r.
  rewrite (dot_sumN_swap D4 B (- c4) (p4_aux (Xhat_path n)) (F4_path n) (fun b => feat4 n (s4_of n b))).
  assert (H4 :
    sumN B (fun b => dot D4 (fun j => - c4 * F4_path n b * p4_aux (Xhat_path n) j) (feat4 n (s4_of n b))) +
    sumN B (fun b => fhat4_path n b * (fl4_path n b - (b_aux4 + / sqrt (INR D4) * dot D4 (p4_aux (X_path n)) (feat4 n (s4_of n b))))) =
    sumN B (fun b => fhat4_path n b * (fl4_path n b - b_aux4)) +
    sumN B (fun b => dot D4 (curr_aux4 D4 c4 (X_path n) (Xhat_path n) (F4_path n) (fhat4_path n) b) (feat4 n (s4_of n b)))).
  { rewrite <- !sumN_plus.
    apply sumN_ext; intros b _.
    unfold curr_aux4.
    replace (fun j : nat => - c4 * F4_path n b * p4_aux (Xhat_path n) j - / sqrt (INR D4) * fhat4_path n b * p4_aux (X_path n) j)
       with (fun j : nat => (- (c4 * F4_path n b)) * p4_aux (Xhat_path n) j + (- (/ sqrt (INR D4) * fhat4_path n b)) * p4_aux (X_path n) j)
      by (apply functional_extensionality; intro; ring).
    replace (fun j : nat => - c4 * F4_path n b * p4_aux (Xhat_path n) j)
       with (fun j : nat => (- (c4 * F4_path n b)) * p4_aux (Xhat_path n) j)
      by (apply functional_extensionality; intro; ring).
    rewrite !dot_add_l, !dot_scale_l; ring. }
  lra.
Qed.

Theorem eq42_post_hst_4sec_phase_grouping
  (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4) :
  dot4 N M D4 Xhat
    {| p4_w   := fun j => p4_w Xnext j - p4_w Xn j;
       p4_pi  := fun j => p4_pi Xnext j - p4_pi Xn j;
       p4_mu  := fun j => p4_mu Xnext j - p4_mu Xn j;
       p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
  - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
  dot4 N M D4 Xhat
    {| p4_w   := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
       p4_pi  := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
       p4_mu  := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
       p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}.
Proof.
  unfold dot4, dot; cbn [p4_w p4_pi p4_mu p4_aux].
  transitivity (
    sumN N (fun j => p4_w Xhat j * (p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j))) +
    sumN M (fun j => p4_pi Xhat j * (p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j))) +
    sumN M (fun j => p4_mu Xhat j * (p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j))) +
    sumN D4 (fun j => p4_aux Xhat j * (p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j)))).
  - assert (Hw :
      sumN N (fun j => p4_w Xhat j * (p4_w Xnext j - p4_w Xn j))
      - sumN N (fun j => p4_w Xhat j * p4_w Drift j)
      - sumN N (fun j => p4_w Xhat j * p4_w xi_step j) =
      sumN N (fun j => p4_w Xhat j * (p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j))))
      by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
    assert (Hpi :
      sumN M (fun j => p4_pi Xhat j * (p4_pi Xnext j - p4_pi Xn j))
      - sumN M (fun j => p4_pi Xhat j * p4_pi Drift j)
      - sumN M (fun j => p4_pi Xhat j * p4_pi xi_step j) =
      sumN M (fun j => p4_pi Xhat j * (p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j))))
      by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
    assert (Hmu :
      sumN M (fun j => p4_mu Xhat j * (p4_mu Xnext j - p4_mu Xn j))
      - sumN M (fun j => p4_mu Xhat j * p4_mu Drift j)
      - sumN M (fun j => p4_mu Xhat j * p4_mu xi_step j) =
      sumN M (fun j => p4_mu Xhat j * (p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j))))
      by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
    assert (Haux :
      sumN D4 (fun j => p4_aux Xhat j * (p4_aux Xnext j - p4_aux Xn j))
      - sumN D4 (fun j => p4_aux Xhat j * p4_aux Drift j)
      - sumN D4 (fun j => p4_aux Xhat j * p4_aux xi_step j) =
      sumN D4 (fun j => p4_aux Xhat j * (p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j))))
      by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
    lra.
  - reflexivity.
Qed.

Theorem eq42b_post_hst_5sec_phase_grouping
  (N M : nat) (Xn Xnext Xhat Drift xi_step : Param5) :
  dot5 N M Xhat
    {| p5_w   := fun j => p5_w Xnext j - p5_w Xn j;
       p5_pi  := fun j => p5_pi Xnext j - p5_pi Xn j;
       p5_mu  := fun j => p5_mu Xnext j - p5_mu Xn j;
       p5_y   := fun j => p5_y Xnext j - p5_y Xn j;
       p5_eta := fun j => p5_eta Xnext j - p5_eta Xn j |}
  - dot5 N M Xhat Drift - dot5 N M Xhat xi_step =
  dot5 N M Xhat
    {| p5_w   := fun j => p5_w Xnext j - (p5_w Xn j + p5_w Drift j + p5_w xi_step j);
       p5_pi  := fun j => p5_pi Xnext j - (p5_pi Xn j + p5_pi Drift j + p5_pi xi_step j);
       p5_mu  := fun j => p5_mu Xnext j - (p5_mu Xn j + p5_mu Drift j + p5_mu xi_step j);
       p5_y   := fun j => p5_y Xnext j - (p5_y Xn j + p5_y Drift j + p5_y xi_step j);
       p5_eta := fun j => p5_eta Xnext j - (p5_eta Xn j + p5_eta Drift j + p5_eta xi_step j) |}.
Proof.
  unfold dot5, dot; cbn [p5_w p5_pi p5_mu p5_y p5_eta].
  assert (Hw :
    sumN N (fun j => p5_w Xhat j * (p5_w Xnext j - p5_w Xn j))
    - sumN N (fun j => p5_w Xhat j * p5_w Drift j)
    - sumN N (fun j => p5_w Xhat j * p5_w xi_step j) =
    sumN N (fun j => p5_w Xhat j * (p5_w Xnext j - (p5_w Xn j + p5_w Drift j + p5_w xi_step j))))
    by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
  assert (Hpi :
    sumN M (fun j => p5_pi Xhat j * (p5_pi Xnext j - p5_pi Xn j))
    - sumN M (fun j => p5_pi Xhat j * p5_pi Drift j)
    - sumN M (fun j => p5_pi Xhat j * p5_pi xi_step j) =
    sumN M (fun j => p5_pi Xhat j * (p5_pi Xnext j - (p5_pi Xn j + p5_pi Drift j + p5_pi xi_step j))))
    by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
  assert (Hmu :
    sumN M (fun j => p5_mu Xhat j * (p5_mu Xnext j - p5_mu Xn j))
    - sumN M (fun j => p5_mu Xhat j * p5_mu Drift j)
    - sumN M (fun j => p5_mu Xhat j * p5_mu xi_step j) =
    sumN M (fun j => p5_mu Xhat j * (p5_mu Xnext j - (p5_mu Xn j + p5_mu Drift j + p5_mu xi_step j))))
    by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
  assert (Hy :
    sumN N (fun j => p5_y Xhat j * (p5_y Xnext j - p5_y Xn j))
    - sumN N (fun j => p5_y Xhat j * p5_y Drift j)
    - sumN N (fun j => p5_y Xhat j * p5_y xi_step j) =
    sumN N (fun j => p5_y Xhat j * (p5_y Xnext j - (p5_y Xn j + p5_y Drift j + p5_y xi_step j))))
    by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
  assert (Heta :
    sumN M (fun j => p5_eta Xhat j * (p5_eta Xnext j - p5_eta Xn j))
    - sumN M (fun j => p5_eta Xhat j * p5_eta Drift j)
    - sumN M (fun j => p5_eta Xhat j * p5_eta xi_step j) =
    sumN M (fun j => p5_eta Xhat j * (p5_eta Xnext j - (p5_eta Xn j + p5_eta Drift j + p5_eta xi_step j))))
    by (rewrite <- !sumN_minus; apply sumN_ext; intros; ring).
  lra.
Qed.

(* ------------------------------------------------------------------------- *)
(* 8. Behavior B Bounded Mixture Policy, Variance-Ratio Density & 4/3 Bound  *)
(* ------------------------------------------------------------------------- *)

Definition mu_mix_pdf (eps m_pi m_mu0 sig_pi sig_mu0 a : R) : R :=
  (1 - eps) * gauss_pdf m_pi sig_pi a + eps * gauss_pdf m_mu0 sig_mu0 a.

Definition rho_mix_from_densities (eps m_pi m_mu0 sig_pi sig_mu0 a : R) : R :=
  gauss_pdf m_pi sig_pi a / mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a.

Definition likelihood_pi_over_mu0 (sig_pi sig_mu0 R_pi R_mu0 : R) : R :=
  (sig_mu0 / sig_pi) * exp (- (R_pi ^ 2) / (2 * sig_pi ^ 2) + (R_mu0 ^ 2) / (2 * sig_mu0 ^ 2)).

Definition rho_mix_rational (eps L_ratio : R) : R :=
  L_ratio / ((1 - eps) * L_ratio + eps).

Theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound
  (eps m_pi m_mu0 sig_pi sig_mu0 a : R) :
  0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
  let R_pi    := a - m_pi in
  let R_mu0   := a - m_mu0 in
  let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 R_pi R_mu0 in
  let pi_val  := gauss_pdf m_pi sig_pi a in
  let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
  (rho_val = rho_mix_rational eps L_ratio) /\
  (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
  (1 / (1 - (1 / 4)) = 4 / 3) /\
  (mu_val * rho_val = pi_val /\ mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val).
Proof.
  intros Heps0 Heps1 Hspi Hsmu0; cbv zeta.
  assert (H2pi : 0 < sqrt (2 * PI)) by (apply sqrt_lt_R0; pose proof PI_RGT_0; lra).
  set (e_pi := - ((a - m_pi) ^ 2) / (2 * sig_pi ^ 2)).
  set (e_mu0 := - ((a - m_mu0) ^ 2) / (2 * sig_mu0 ^ 2)).
  assert (Hexp_pi : 0 < exp e_pi) by apply exp_pos.
  assert (Hexp_mu0 : 0 < exp e_mu0) by apply exp_pos.
  assert (Hpi_pos : 0 < gauss_pdf m_pi sig_pi a).
  { unfold gauss_pdf; fold e_pi.
    apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; nra | exact Hexp_pi]. }
  assert (Hmu0_pos : 0 < gauss_pdf m_mu0 sig_mu0 a).
  { unfold gauss_pdf; fold e_mu0.
    apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; nra | exact Hexp_mu0]. }
  assert (Hmu_pos : 0 < mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a).
  { unfold mu_mix_pdf; nra. }
  assert (HL_eq : likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) =
                  gauss_pdf m_pi sig_pi a / gauss_pdf m_mu0 sig_mu0 a).
  { unfold likelihood_pi_over_mu0, gauss_pdf.
    replace (- ((a - m_pi) ^ 2) / (2 * sig_pi ^ 2) + ((a - m_mu0) ^ 2) / (2 * sig_mu0 ^ 2))
       with (e_pi + (- e_mu0))
      by (unfold e_pi, e_mu0; lra).
    rewrite exp_plus, exp_Ropp.
    fold e_pi e_mu0.
    field; repeat split; nra. }
  assert (Hrat : rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
                 rho_mix_rational eps (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))).
  { rewrite HL_eq; unfold rho_mix_from_densities, rho_mix_rational, mu_mix_pdf.
    assert (Hdiv_pos : 0 < gauss_pdf m_pi sig_pi a / gauss_pdf m_mu0 sig_mu0 a)
      by (unfold Rdiv; apply Rmult_lt_0_compat; [exact Hpi_pos | apply Rinv_0_lt_compat; exact Hmu0_pos]).
    field; repeat split; nra. }
  assert (Hrho_pos : 0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a).
  { unfold rho_mix_from_densities, Rdiv; apply Rmult_lt_0_compat;
      [exact Hpi_pos | apply Rinv_0_lt_compat; exact Hmu_pos]. }
  assert (Hrho_ub : rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)).
  { unfold rho_mix_from_densities.
    apply (Rmult_le_reg_r (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a) _ _ Hmu_pos).
    replace ((gauss_pdf m_pi sig_pi a / mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a) *
             mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a)
       with (gauss_pdf m_pi sig_pi a) by (field; lra).
    apply (Rmult_le_reg_r (1 - eps) _ _ ltac:(lra)).
    replace (1 / (1 - eps) * mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a * (1 - eps))
       with (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a) by (field; lra).
    unfold mu_mix_pdf; nra. }
  repeat split.
  - exact Hrat.
  - exact Hrho_pos.
  - exact Hrho_ub.
  - field.
  - unfold rho_mix_from_densities; field; lra.
  - replace (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
             (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2))
       with (gauss_pdf m_pi sig_pi a * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a)
      by (unfold rho_mix_from_densities; field; lra).
    nra.
Qed.

(* ------------------------------------------------------------------------- *)
(* 9. Dynamic Mixture Markov Kernel Conservation & Canonical Lyapunov Form   *)
(* ------------------------------------------------------------------------- *)

Definition P_mix_kernel (eps : R) (P_pi P_mu0 : nat -> nat -> R) (s sp : nat) : R :=
  (1 - eps) * P_pi s sp + eps * P_mu0 s sp.

Theorem eq44_dynamic_mixture_markov_kernel_mass_conservation
  (S_cnt : nat) (eps : R) (p_cur : Vec) (P_pi P_mu0 : nat -> nat -> R) :
  (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
  (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
  sumN S_cnt p_cur = 1 ->
  (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
  sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1.
Proof.
  intros Hpi Hmu0 Hp.
  assert (Hrow : forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1).
  { intros s Hs; unfold P_mix_kernel.
    transitivity ((1 - eps) * sumN S_cnt (fun sp => P_pi s sp) + eps * sumN S_cnt (fun sp => P_mu0 s sp)).
    - rewrite <- !sumN_scale_l, <- sumN_plus; reflexivity.
    - rewrite (Hpi s Hs), (Hmu0 s Hs); ring. }
  split; [exact Hrow |].
  rewrite sumN_comm.
  transitivity (sumN S_cnt p_cur); [| exact Hp].
  apply sumN_ext; intros s Hs.
  transitivity (p_cur s * sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp)).
  - rewrite <- sumN_scale_l; reflexivity.
  - rewrite (Hrow s Hs); ring.
Qed.

Theorem eq45_closed_canonical_covariance_lyapunov_symmetry
  (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat) :
  (i < D)%nat -> (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
  let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
  mat_trans P_next i k = P_next i k.
Proof.
  intros Hi Hk HsymP HsymS P_next.
  unfold P_next, mat_trans, mat_add, mat_mul.
  rewrite (HsymS k i Hk Hi).
  apply f_equal2; [| reflexivity].
  transitivity (sumN D (fun j => sumN D (fun m => A_dyn k m * P m j * A_dyn i j))).
  - apply sumN_ext; intros j Hj; rewrite <- sumN_scale_r; apply sumN_ext; intros m Hm; ring.
  - rewrite sumN_comm.
    apply sumN_ext; intros m Hm.
    rewrite <- sumN_scale_r.
    apply sumN_ext; intros j Hj.
    rewrite (HsymP j m Hj Hm); ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* 10. NGQ Functional Pushforward, Frechet Covariance & Quantile Quenched OP *)
(* ------------------------------------------------------------------------- *)

Theorem eq46_functional_particle_pushforward_conservation
  (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat) :
  sumN Q wq = 1 ->
  (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
    sumN Q (fun q => wq q * z_next q i) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
    sumN Q (fun q => wq q * (z_next q i * z_next q k)).
Proof.
  intros Hw Hind; repeat split.
  - rewrite sumN_comm.
    transitivity (sumN Q wq); [| exact Hw].
    apply sumN_ext; intros q Hq.
    transitivity (wq q * sumN S_cnt (fun s => ind_state q s));
      [rewrite <- sumN_scale_l; reflexivity | rewrite (Hind q Hq); ring].
  - rewrite sumN_comm; apply sumN_ext; intros q Hq.
    transitivity ((wq q * z_next q i) * sumN S_cnt (fun s => ind_state q s)).
    + rewrite <- sumN_scale_l; apply sumN_ext; intros s _; ring.
    + rewrite (Hind q Hq); ring.
  - rewrite sumN_comm; apply sumN_ext; intros q Hq.
    transitivity ((wq q * (z_next q i * z_next q k)) * sumN S_cnt (fun s => ind_state q s)).
    + rewrite <- sumN_scale_l; apply sumN_ext; intros s _; ring.
    + rewrite (Hind q Hq); ring.
Qed.

Theorem eq47_ngq_frechet_mean_and_symmetric_covariance_evolution
  (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat) :
  let z_bar   := fun r => sumN Q (fun q => wq q * z q r) in
  let dz_bar  := fun r => sumN Q (fun q => wq q * dz q r) in
  let Sig_zz  := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
  let C_ng    := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
  let Sig_dd  := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
  let M_next  := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
  (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
  (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
                           ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
  (M_next k i = M_next i k).
Proof.
  intros z_bar dz_bar Sig_zz C_ng Sig_dd M_next.
  repeat split.
  - unfold z_bar, dz_bar; rewrite <- sumN_plus; apply sumN_ext; intros q _; ring.
  - unfold M_next, Sig_zz, C_ng, Sig_dd; symmetry; rewrite <- !sumN_plus; apply sumN_ext; intros q _; ring.
  - unfold M_next, Sig_zz, C_ng, Sig_dd.
    assert (Hzz : sumN Q (fun q => wq q * (z q k - z_bar k) * (z q i - z_bar i)) =
                  sumN Q (fun q => wq q * (z q i - z_bar i) * (z q k - z_bar k)))
      by (apply sumN_ext; intros q _; ring).
    assert (Hdd : sumN Q (fun q => wq q * (dz q k - dz_bar k) * (dz q i - dz_bar i)) =
                  sumN Q (fun q => wq q * (dz q i - dz_bar i) * (dz q k - dz_bar k)))
      by (apply sumN_ext; intros q _; ring).
    lra.
Qed.

Definition pos_part_R (x : R) : R := Rmax x 0.

Definition quenched_quantile_raw_weight (F_q F_star cw_norm c_star : R) : R :=
  / (1 + (pos_part_R (Rabs F_q / F_star - 1))^2 + (pos_part_R (cw_norm / c_star - 1))^2).

Definition span_cov_rect_base (S_cnt N : nat) (inv_N : R) (Phi Psi M_s : Mat) : Mat :=
  fun j1 j2 =>
    inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      Phi s1 j1 * M_s s1 s2 * Psi s2 j2)).

Lemma sumN_nonneg_base (n : nat) (f : nat -> R) :
  (forall q, (q < n)%nat -> 0 <= f q) -> 0 <= sumN n f.
Proof.
  induction n as [|k IH]; cbn [sumN]; [lra |].
  intro Hf; assert (H1 : 0 <= sumN k f) by (apply IH; intros q Hq; apply Hf; lia).
  assert (H2 : 0 <= f k) by (apply Hf; lia).
  lra.
Qed.

Lemma sumN_ge_pair_base (n : nat) (g : nat -> R) :
  (2 <= n)%nat -> (forall q, 0 <= g q) -> g 0%nat + g 1%nat <= sumN n g.
Proof.
  intros Hn Hg.
  replace n with (2 + (n - 2))%nat by lia.
  induction (n - 2)%nat as [|m IHm].
  - cbn [Nat.add sumN]; lra.
  - replace (2 + S m)%nat with (S (2 + m))%nat by lia.
    cbn [sumN]; pose proof (Hg (2 + m)%nat); lra.
Qed.

Lemma sumN_elem_le_base (n : nat) (g : nat -> R) (q : nat) :
  (q < n)%nat -> (forall r, (r < n)%nat -> 0 <= g r) -> g q <= sumN n g.
Proof.
  induction n as [|k IH]; cbn [sumN]; [lia |].
  intros Hq Hg.
  destruct (Nat.eq_dec q k) as [Heq | Hne].
  - subst q; pose proof (sumN_nonneg_base k g (fun r Hr => Hg r ltac:(lia))); lra.
  - assert (Hlt : (q < k)%nat) by lia.
    pose proof (IH Hlt (fun r Hr => Hg r ltac:(lia))).
    pose proof (Hg k ltac:(lia)); lra.
Qed.

Lemma sumN_elem_lt_of_pos_base (n : nat) (g : nat -> R) (q : nat) :
  (2 <= n)%nat -> (q < n)%nat -> (forall r, 0 < g r) -> g q < sumN n g.
Proof.
  intros Hn Hq Hg.
  replace n with (2 + (n - 2))%nat in * by lia.
  induction (n - 2)%nat as [|m IHm].
  - assert (q = 0%nat \/ q = 1%nat) as [-> | ->] by lia;
      cbn [Nat.add sumN]; pose proof (Hg 0%nat); pose proof (Hg 1%nat); lra.
  - replace (2 + S m)%nat with (S (2 + m))%nat in * by lia.
    cbn [sumN].
    destruct (Nat.eq_dec q (2 + m)%nat) as [Heq | Hne].
    + subst q.
      assert (Hp : g 0%nat + g 1%nat <= sumN (2 + m) g)
        by (apply sumN_ge_pair_base; [lia | intro r; left; apply Hg]).
      pose proof (Hg 0%nat); pose proof (Hg 1%nat); lra.
    + assert (Hlt : (q < 2 + m)%nat) by lia.
      pose proof (IHm ltac:(lia) Hlt); pose proof (Hg (2 + m)%nat); lra.
Qed.

Theorem eq48_quenched_quantile_damping_bessel_and_rect_gram
  (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : R)
  (Phi Psi M1 M2 : Mat) :
  (2 <= Q)%nat ->
  let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
  let Z_norm    := sumN Q omega_raw in
  let w_R_q     := fun q => omega_raw q / Z_norm in
  let P1        := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
  let P2        := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
  let K_L       := gram_from_Phi N inv_N Phi in
  let K_R       := gram_from_Phi N inv_N Psi in
  (forall q, 0 < omega_raw q /\ omega_raw q <= 1) /\
  (0 < Z_norm /\ sumN Q w_R_q = 1) /\
  (0 < 1 - sumN Q (fun q => (w_R_q q)^2)) /\
  (frob_inner N P1 P2 =
   sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
     sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
       K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))).
Proof.
  intros HQ2 omega_raw Z_norm w_R_q P1 P2 K_L K_R.
  assert (Hom_bd : forall q, 0 < omega_raw q /\ omega_raw q <= 1).
  { intro q; unfold omega_raw, quenched_quantile_raw_weight.
    set (d := 1 + (pos_part_R (Rabs (F_vec q) / F_star - 1))^2 + (pos_part_R (cw_norm_vec q / c_star - 1))^2).
    assert (Hd1 : 1 <= d) by (unfold d; nra).
    split.
    - apply Rinv_0_lt_compat; lra.
    - apply (Rmult_le_reg_r d _ _ ltac:(lra)).
      rewrite Rinv_l by lra; lra. }
  assert (HZ_ge : omega_raw 0%nat + omega_raw 1%nat <= Z_norm).
  { unfold Z_norm; apply sumN_ge_pair_base; [exact HQ2 | intro q; left; exact (proj1 (Hom_bd q))]. }
  assert (HZ_pos : 0 < Z_norm).
  { pose proof (proj1 (Hom_bd 0%nat)); pose proof (proj1 (Hom_bd 1%nat)); lra. }
  assert (Hw_sum : sumN Q w_R_q = 1).
  { unfold w_R_q, Rdiv; rewrite sumN_scale_r; fold Z_norm; field; lra. }
  split; [exact Hom_bd | split; [split; [exact HZ_pos | exact Hw_sum] | split]].
  - set (f_term := fun q => w_R_q q - (w_R_q q)^2).
    assert (Hw_lt1 : forall q, (q < Q)%nat -> w_R_q q < 1).
    { intros q Hq; unfold w_R_q.
      apply (Rmult_lt_reg_r Z_norm _ _ HZ_pos).
      replace (omega_raw q / Z_norm * Z_norm) with (omega_raw q) by (field; lra).
      replace (1 * Z_norm) with Z_norm by ring.
      unfold Z_norm; apply sumN_elem_lt_of_pos_base; [exact HQ2 | exact Hq | intro r; exact (proj1 (Hom_bd r))]. }
    assert (Hf_nn : forall q, (q < Q)%nat -> 0 <= f_term q).
    { intros q Hq; unfold f_term.
      assert (H0 : 0 < w_R_q q)
        by (unfold w_R_q, Rdiv; apply Rmult_lt_0_compat; [exact (proj1 (Hom_bd q)) | apply Rinv_0_lt_compat; exact HZ_pos]).
      pose proof (Hw_lt1 q Hq); nra. }
    assert (Hf0_pos : 0 < f_term 0%nat).
    { unfold f_term.
      assert (H0 : 0 < w_R_q 0%nat)
        by (unfold w_R_q, Rdiv; apply Rmult_lt_0_compat; [exact (proj1 (Hom_bd 0%nat)) | apply Rinv_0_lt_compat; exact HZ_pos]).
      pose proof (Hw_lt1 0%nat ltac:(lia)); nra. }
    assert (Hf0_le : f_term 0%nat <= sumN Q f_term)
      by (apply sumN_elem_le_base; [lia | exact Hf_nn]).
    assert (Hsum_f : sumN Q f_term = 1 - sumN Q (fun q => (w_R_q q)^2)).
    { unfold f_term; rewrite sumN_minus, Hw_sum; reflexivity. }
    lra.
  - unfold frob_inner, P1, P2, span_cov_rect_base, K_L, K_R, gram_from_Phi.
    transitivity (sumN N (fun j1 => sumN N (fun j2 =>
      sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
        sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
          (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2))))))).
    + apply sumN_ext; intros j1 _; apply sumN_ext; intros j2 _.
      set (U := sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 j1 * M1 s1 s2 * Psi s2 j2))).
      set (V := sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 j1 * M2 t1 t2 * Psi t2 j2))).
      replace ((inv_N * U) * (inv_N * V)) with ((inv_N * inv_N) * (U * V)) by ring.
      unfold U, V; rewrite sumN_mul_prod, <- sumN_scale_l.
      apply sumN_ext; intros s1 _; rewrite <- sumN_scale_l.
      transitivity (
        sumN S_cnt (fun t1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
          (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2)))).
      * apply sumN_ext; intros t1 _.
        rewrite sumN_mul_prod, <- sumN_scale_l.
        apply sumN_ext; intros s2 _; rewrite <- sumN_scale_l.
        apply sumN_ext; intros t2 _; ring.
      * rewrite sumN_comm; reflexivity.
    + transitivity (sumN N (fun j1 => sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
        sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => sumN N (fun j2 =>
          (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2))))))).
      * apply sumN_ext; intros j1 _.
        rewrite sumN_comm; apply sumN_ext; intros s1 _.
        rewrite sumN_comm; apply sumN_ext; intros s2 _.
        rewrite sumN_comm; apply sumN_ext; intros t1 _.
        rewrite sumN_comm; reflexivity.
      * transitivity (sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => sumN N (fun j1 => sumN N (fun j2 =>
            (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2))))))).
        -- rewrite sumN_comm; apply sumN_ext; intros s1 _.
           rewrite sumN_comm; apply sumN_ext; intros s2 _.
           rewrite sumN_comm; apply sumN_ext; intros t1 _.
           rewrite sumN_comm; reflexivity.
        -- apply sumN_ext; intros s1 _; apply sumN_ext; intros s2 _;
           apply sumN_ext; intros t1 _; apply sumN_ext; intros t2 _.
           set (G1 := sumN N (fun j1 => Phi s1 j1 * Phi t1 j1)).
           set (G2 := sumN N (fun j2 => Psi s2 j2 * Psi t2 j2)).
           symmetry.
           replace (inv_N * G1 * M1 s1 s2 * (inv_N * G2) * M2 t1 t2)
              with ((inv_N * inv_N * M1 s1 s2 * M2 t1 t2) * (G1 * G2)) by ring.
           unfold G1, G2; rewrite sumN_mul_prod, <- sumN_scale_l.
           apply sumN_ext; intros j1 _; rewrite <- sumN_scale_l.
           apply sumN_ext; intros j2 _; ring.
Qed.
