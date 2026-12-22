From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0031_step10_closed_macro_evolution_and_symmetry :
  forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  forall (A_dyn Sigma_step : Mat),
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
  forall (S_cnt : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat) (i2 k2 : nat),
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  forall (B2 : nat) (c_start : Vec) (h_step : nat -> Vec) (i3 j3 : nat),
  forall (S2 N : nat) (inv_N : R) (Phi M1 M2 : Mat),
  (let B_r := INR B in
   let R_mat := mat_mul D P (mat_trans A) in
   let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
   let bbT := mat_outer bbar bbar in
   let I_p_A := mat_add mat_id A in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) +
      ((B_r - 1) / B_r) * APA i k =
    mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
   (B = 1%nat ->
    mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
    P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k))
  /\
  (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
   mat_trans P_next i k = P_next i k)
  /\
  (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
   sumN S_cnt
     (fun s => p0 s * (W0 s i2 k2 + mu0 s i2 * mu0 s k2) +
               p1 s * (W1 s i2 k2 + mu1 s i2 * mu1 s k2)) -
   cbar i2 * cbar k2 =
   sumN S_cnt
     (fun s => p0 s * (W0 s i2 k2 + (mu0 s i2 - cbar i2) * (mu0 s k2 - cbar k2)) +
               p1 s * (W1 s i2 k2 + (mu1 s i2 - cbar i2) * (mu1 s k2 - cbar k2))))
  /\
  (let C_B := acc_prefix B2 h_step in
   (c_start i3 + C_B i3) * (c_start j3 + C_B j3) =
   c_start i3 * c_start j3 + c_start i3 * C_B j3 + C_B i3 * c_start j3 +
   sumN B2
     (fun k => acc_prefix k h_step i3 * h_step k j3 +
               h_step k i3 * acc_prefix k h_step j3 +
               h_step k i3 * h_step k j3))
  /\
  (let P1 := span_cov S2 N inv_N Phi M1 in
   let P2 := span_cov S2 N inv_N Phi M2 in
   let K := gram_from_Phi N inv_N Phi in
   frob_inner N P1 P2 =
   sumN S2
     (fun s1 => sumN S2
       (fun s2 => sumN S2
         (fun t1 => sumN S2
           (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))).
Proof.
  intros D B P A Q1 bbar i k HB Hi Hk HP
         A_dyn Sigma_step HSigma
         S_cnt p0 p1 mu0 mu1 W0 W1 i2 k2 Hsum
         B2 c_start h_step i3 j3 S2 N inv_N Phi M1 M2.
  split.
  - exact (eq30_macroscopic_noise_covariance_evolution_equivalence
             D B P A Q1 bbar i k HB Hi Hk HP).
  - split.
    + exact (eq45_closed_canonical_covariance_lyapunov_symmetry
               D P A_dyn Sigma_step i k Hi Hk HP HSigma).
    + split.
      * exact (eq34_two_phase_state_conditional_total_covariance
                 S_cnt p0 p1 mu0 mu1 W0 W1 i2 k2 Hsum).
      * split.
        -- exact (eq37_markov_intra_batch_forward_backward_bridge_identity
                   B2 c_start h_step i3 j3).
        -- exact (eq32_highdim_frobenius_gram_isometry
                   S2 N inv_N Phi M1 M2).
Qed.
