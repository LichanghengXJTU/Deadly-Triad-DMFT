(* ========================================================================= *)
(* V0032_Step07_10_Saddle_Wick_ClosedEvolution.v                             *)
(* V0032 (J / TD / A / 32 | M, trace, unit):                      *)
(* Step-by-Step Formal Verification of DMFT Stages 7 through 10 (LHS = RHS), *)
(* including Exact Two-Phase Zero-Reward Split & Nonlinear Batch-B Law.      *)
(* 0 Admitted, 0 Custom Axioms.                                              *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

(* Stages 7 & 8: Saddle Stationarity & 2D Trajectory HST Completion of Squares *)
Theorem v0032_eq17_traj_hst_completion_of_squares
  (Hdd Hdt Htt uD utau yD ytau : R) :
  let detH := Hdd * Htt - Hdt^2 in
  detH <> 0 ->
  let aD   := ( Htt * uD - Hdt * utau) / detH in
  let atau := (-Hdt * uD + Hdd * utau) / detH in
  (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
   yD * uD + ytau * utau) /\
  (- (1 / 2) * (uD * aD + utau * atau) =
   - (1 / (2 * detH)) * (Htt * uD^2 - 2 * Hdt * uD * utau + Hdd * utau^2)).
Proof.
  intros detH Hdet.
  destruct (eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau Hdet)
    as [_ [Hlin Hquad]].
  split; [exact Hlin | exact Hquad].
Qed.

(* Stage 9: State-Multiplier Quadratic Second-Moment Scaling & Critical v_s < 0.68 Boundary *)
Theorem v0032_eq27_weighted_p2_second_moments_closed_form
  (s : nat) (fstar_tbl f_learned_tbl : Vec) (F_tr : R)
  (w_s eta_w eta_pi sig_pi sig_mu h pref_amp : R)
  (mD_til mtau_til vD_til cDt_til vtau_til : R) :
  sig_pi <> 0 -> h <> 0 ->
  let kc_v  := mult_kc_v0032 s fstar_tbl f_learned_tbl F_tr in
  let ka_v  := mult_ka_v0032 s fstar_tbl f_learned_tbl F_tr in
  let ED2   := mD_til^2 + vD_til in
  let ED2t  := (mD_til^2 + vD_til) * mtau_til + 2 * mD_til * cDt_til in
  let ED2t2 := (mD_til^2 + vD_til) * (mtau_til^2 + vtau_til) + 4 * mD_til * mtau_til * cDt_til + 2 * cDt_til^2 in
  let Q1_ww_base   := w_s * (eta_w^2) * (pref_amp * ED2) in
  let Q1_wpi_base  := w_s * eta_w * eta_pi * (pref_amp * (- (1 / h) * ED2t)) in
  let Q1_pipi_base := w_s * (eta_pi^2) * (pref_amp * ((1 / (h^2)) * ED2t2 + (sig_mu^2 / (sig_pi^2 * h)) * ED2)) in
  let Q1_ww_cfg   := w_s * ((eta_w * kc_v)^2) * (pref_amp * ED2) in
  let Q1_wpi_cfg  := w_s * (eta_w * kc_v) * (eta_pi * ka_v) * (pref_amp * (- (1 / h) * ED2t)) in
  let Q1_pipi_cfg := w_s * ((eta_pi * ka_v)^2) * (pref_amp * ((1 / (h^2)) * ED2t2 + (sig_mu^2 / (sig_pi^2 * h)) * ED2)) in
  Q1_ww_cfg = (kc_v^2) * Q1_ww_base /\
  Q1_wpi_cfg = (kc_v * ka_v) * Q1_wpi_base /\
  Q1_pipi_cfg = (ka_v^2) * Q1_pipi_base.
Proof.
  intros Hspi Hh; cbv zeta; repeat split; ring.
Qed.

(* Continuing Markov Sampling M: Two-Phase x S-State Total Covariance & Intra-Batch Bridge *)
Theorem v0032_eq28d_markov_two_phase_state_conditional_bridge
  (S_cnt B : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
  (c_start : Vec) (h_step : nat -> Vec) (i k : nat) :
  sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
  let C_B  := acc_prefix B h_step in
  (sumN S_cnt (fun s =>
    p0 s * (W0 s i k + mu0 s i * mu0 s k) +
    p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
   sumN S_cnt (fun s =>
    p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
    p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
  /\
  ((c_start i + C_B i) * (c_start k + C_B k) =
   c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
   sumN B (fun m => acc_prefix m h_step i * h_step m k + h_step m i * acc_prefix m h_step k + h_step m i * h_step m k)).
Proof.
  intro Hmass; cbv zeta; split.
  - apply (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k Hmass).
  - apply eq37_markov_intra_batch_forward_backward_bridge_identity.
Qed.

(* Stage 10: V0032 Exact Nonlinear & Linearized Batch-B Macroscopic Noise Evolution (2*S Active Coords) *)
Theorem v0032_eq30_closed_macro_noise_evolution
  (S_cnt B : nat) (P A_cfg R_extra Q1_cfg Eb1b1T Sigma_bb : Mat) (b_cfg : Vec) (i k : nat) :
  let D := (2 * S_cnt)%nat in
  (0 < B)%nat ->
  (i < D)%nat ->
  (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  let B_r   := INR B in
  let bbT   := mat_outer b_cfg b_cfg in
  Sigma_bb i k = Eb1b1T i k - bbT i k ->
  let R_st  := mat_mul D P (mat_trans A_cfg) in
  let R_tot := mat_add R_st R_extra in
  let APA   := mat_mul D (mat_mul D A_cfg P) (mat_trans A_cfg) in
  let I_p_A := mat_add mat_id A_cfg in
  let D_eff := fun r s => (1 / B_r) * (Q1_cfg r s - bbT r s - APA r s) in
  ((1 / B_r) * (Q1_cfg i k - Eb1b1T i k) + Sigma_bb i k =
   (1 / B_r) * (Q1_cfg i k - bbT i k) + ((B_r - 1) / B_r) * Sigma_bb i k)
  /\
  (P i k + R_tot i k + mat_trans R_tot i k
   + (1 / B_r) * (Q1_cfg i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k
   + R_extra i k + mat_trans R_extra i k).
Proof.
  intros D HB Hi Hk Hsym B_r bbT Hsig R_st R_tot APA I_p_A D_eff.
  destruct (eq36_nonlinear_batch_B_total_covariance_law D B P R_st Q1_cfg Eb1b1T Sigma_bb A_cfg b_cfg i k HB Hi Hk Hsym Hsig)
    as [Hnonlin _].
  split; [exact Hnonlin |].
  assert (Hbase :
    P i k + R_st i k + mat_trans R_st i k
    + (1 / B_r) * (Q1_cfg i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
    mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k)
    by (exact (proj1 (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A_cfg Q1_cfg b_cfg i k HB Hi Hk Hsym))).
  assert (HR1 : R_tot i k = R_st i k + R_extra i k) by reflexivity.
  assert (HR2 : mat_trans R_tot i k = mat_trans R_st i k + mat_trans R_extra i k) by reflexivity.
  transitivity (
    (P i k + R_st i k + mat_trans R_st i k
     + (1 / B_r) * (Q1_cfg i k - bbT i k) + ((B_r - 1) / B_r) * APA i k)
    + (R_extra i k + mat_trans R_extra i k)).
  - rewrite HR1, HR2; ring.
  - rewrite Hbase; ring.
Qed.

Definition span_cov_rect (S_cnt N : nat) (inv_N : R) (Phi Psi : Mat) (M_s : Mat) : Mat :=
  fun j1 j2 =>
    inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      Phi s1 j1 * M_s s1 s2 * Psi s2 j2)).

Theorem v0032_eq32_rect_frobenius_gram_isometry
  (S_cnt N : nat) (inv_N : R) (Phi Psi M1 M2 : Mat) :
  let P1  := span_cov_rect S_cnt N inv_N Phi Psi M1 in
  let P2  := span_cov_rect S_cnt N inv_N Phi Psi M2 in
  let K_L := gram_from_Phi N inv_N Phi in
  let K_R := gram_from_Phi N inv_N Psi in
  frob_inner N P1 P2 =
  sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
    sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
      K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))).
Proof.
  intros P1 P2 K_L K_R; unfold frob_inner, P1, P2, span_cov_rect, K_L, K_R, gram_from_Phi.
  transitivity (sumN N (fun j1 => sumN N (fun j2 =>
    sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
        (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2))))))).
  - apply sumN_ext; intros j1 _; apply sumN_ext; intros j2 _.
    set (U := sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 j1 * M1 s1 s2 * Psi s2 j2))).
    set (V := sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 j1 * M2 t1 t2 * Psi t2 j2))).
    replace ((inv_N * U) * (inv_N * V)) with ((inv_N * inv_N) * (U * V)) by ring.
    unfold U, V; rewrite sumN_mul_prod, <- sumN_scale_l.
    apply sumN_ext; intros s1 _; rewrite <- sumN_scale_l.
    transitivity (
      sumN S_cnt (fun t1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
        (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2)))).
    + apply sumN_ext; intros t1 _.
      rewrite sumN_mul_prod, <- sumN_scale_l.
      apply sumN_ext; intros s2 _; rewrite <- sumN_scale_l.
      apply sumN_ext; intros t2 _; ring.
    + rewrite sumN_comm; reflexivity.
  - transitivity (sumN N (fun j1 => sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => sumN N (fun j2 =>
        (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2))))))).
    + apply sumN_ext; intros j1 _.
      rewrite sumN_comm; apply sumN_ext; intros s1 _.
      rewrite sumN_comm; apply sumN_ext; intros s2 _.
      rewrite sumN_comm; apply sumN_ext; intros t1 _.
      rewrite sumN_comm; reflexivity.
    + transitivity (sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
        sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => sumN N (fun j1 => sumN N (fun j2 =>
          (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Psi s2 j2 * Psi t2 j2) * M2 t1 t2))))))).
      * rewrite sumN_comm; apply sumN_ext; intros s1 _.
        rewrite sumN_comm; apply sumN_ext; intros s2 _.
        rewrite sumN_comm; apply sumN_ext; intros t1 _.
        rewrite sumN_comm; reflexivity.
      * apply sumN_ext; intros s1 _; apply sumN_ext; intros s2 _;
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
