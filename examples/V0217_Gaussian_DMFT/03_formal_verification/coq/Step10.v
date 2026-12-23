From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0217_step10_closed_macro_evolution_and_symmetry :
  forall (D_span B_batch : nat)
         (P_macro A_dyn Q1 Sigma_step : Mat)
         (bbar : Vec)
         (i30 k30 i45 k45 : nat)
         (S_cnt : nat)
         (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (i34 k34 : nat)
         (B_bridge : nat)
         (c_start : Vec)
         (h_step : nat -> Vec)
         (i37 j37 : nat)
         (S32 N32 : nat)
         (inv_N : R)
         (Phi M1 M2 : Mat),
  (0 < B_batch)%nat ->
  (i30 < D_span)%nat ->
  (k30 < D_span)%nat ->
  (forall r_s s_s,
     (r_s < D_span)%nat -> (s_s < D_span)%nat ->
     P_macro r_s s_s = P_macro s_s r_s) ->
  (i45 < D_span)%nat ->
  (k45 < D_span)%nat ->
  (forall r_s s_s,
     (r_s < D_span)%nat -> (s_s < D_span)%nat ->
     Sigma_step r_s s_s = Sigma_step s_s r_s) ->
  sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  (let B_r := INR B_batch in
   let R_mat := mat_mul D_span P_macro (mat_trans A_dyn) in
   let APA := mat_mul D_span (mat_mul D_span A_dyn P_macro) (mat_trans A_dyn) in
   let bbT := mat_outer bbar bbar in
   let I_p_A := mat_add mat_id A_dyn in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   (P_macro i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
      (1 / B_r) * (Q1 i30 k30 - bbT i30 k30) +
      ((B_r - 1) / B_r) * APA i30 k30 =
    mat_mul D_span (mat_mul D_span I_p_A P_macro) (mat_trans I_p_A) i30 k30 +
      D_eff i30 k30) /\
   (B_batch = 1%nat ->
    mat_mul D_span (mat_mul D_span I_p_A P_macro) (mat_trans I_p_A) i30 k30 +
      D_eff i30 k30 =
    P_macro i30 k30 + mat_mul D_span P_macro (mat_trans A_dyn) i30 k30 +
      mat_mul D_span A_dyn P_macro i30 k30 + Q1 i30 k30 - bbT i30 k30)) /\
  (let P_next :=
     mat_add (mat_mul D_span (mat_mul D_span A_dyn P_macro) (mat_trans A_dyn))
             Sigma_step in
   mat_trans P_next i45 k45 = P_next i45 k45) /\
  (let cbar := fun r =>
     sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
   sumN S_cnt (fun s =>
     p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
     p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) -
     cbar i34 * cbar k34 =
   sumN S_cnt (fun s =>
     p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
     p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) /\
  (let C_B := acc_prefix B_bridge h_step in
   (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
   c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
   sumN B_bridge (fun k =>
     acc_prefix k h_step i37 * h_step k j37 +
     h_step k i37 * acc_prefix k h_step j37 +
     h_step k i37 * h_step k j37)) /\
  (let P1 := span_cov S32 N32 inv_N Phi M1 in
   let P2 := span_cov S32 N32 inv_N Phi M2 in
   let K := gram_from_Phi N32 inv_N Phi in
   frob_inner N32 P1 P2 =
   sumN S32 (fun s1 => sumN S32 (fun s2 => sumN S32 (fun t1 => sumN S32 (fun t2 =>
     K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))).
Proof.
  intros D_span B_batch P_macro A_dyn Q1 Sigma_step bbar
         i30 k30 i45 k45 S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34
         B_bridge c_start h_step i37 j37 S32 N32 inv_N Phi M1 M2
         H_Bpos H_i30 H_k30 H_Psym H_i45 H_k45 H_Sig_sym H_prob.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - exact (eq30_macroscopic_noise_covariance_evolution_equivalence
             D_span B_batch P_macro A_dyn Q1 bbar i30 k30
             H_Bpos H_i30 H_k30 H_Psym).
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D_span P_macro A_dyn Sigma_step i45 k45
             H_i45 H_k45 H_Psym H_Sig_sym).
  - exact (eq34_two_phase_state_conditional_total_covariance
             S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34 H_prob).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B_bridge c_start h_step i37 j37).
  - exact (eq32_highdim_frobenius_gram_isometry
             S32 N32 inv_N Phi M1 M2).
Qed.
