From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0110_step10_closed_macro_evolution_and_symmetry :
  forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
    (D45 : nat) (P45 A45 Sig45 : Mat) (i45 k45 : nat)
    (S32 N32 : nat) (invN32 : R) (Phi32 M1_32 M2_32 : Mat)
    (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
    (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sig45 r s = Sig45 s r) ->
    sumN S34 (fun s => p0 s + p1 s) = 1 ->
    (let B_r := INR B in
     let R_mat := mat_mul D P (mat_trans A) in
     let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A in
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B = 1%nat ->
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) /\
    (let P_next := mat_add (mat_mul D45 (mat_mul D45 A45 P45) (mat_trans A45)) Sig45 in
     mat_trans P_next i45 k45 = P_next i45 k45) /\
    (let P1 := span_cov S32 N32 invN32 Phi32 M1_32 in
     let P2 := span_cov S32 N32 invN32 Phi32 M2_32 in
     let K := gram_from_Phi N32 invN32 Phi32 in
     frob_inner N32 P1 P2 =
     sumN S32 (fun s1 => sumN S32 (fun s2 => sumN S32 (fun t1 => sumN S32 (fun t2 =>
       K s1 t1 * M1_32 s1 s2 * K s2 t2 * M2_32 t1 t2))))) /\
    (let cbar := fun r => sumN S34 (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S34 (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) + p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
     sumN S34 (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
                            p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) /\
    (let C_B := acc_prefix B37 h_step in
     (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
     c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
     sumN B37 (fun k0 => acc_prefix k0 h_step i37 * h_step k0 j37 +
                         h_step k0 i37 * acc_prefix k0 h_step j37 +
                         h_step k0 i37 * h_step k0 j37)).
Proof.
  intros D B P A Q1 bbar i k D45 P45 A45 Sig45 i45 k45
         S32 N32 invN32 Phi32 M1_32 M2_32
         S34 p0 p1 mu0 mu1 W0 W1 i34 k34
         B37 c_start h_step i37 j37
         HB0 Hi Hk HP Hi45 Hk45 HP45 HSig45 Hprob.
  split.
  - exact (eq30_macroscopic_noise_covariance_evolution_equivalence
             D B P A Q1 bbar i k HB0 Hi Hk HP).
  - split.
    + exact (eq45_closed_canonical_covariance_lyapunov_symmetry
               D45 P45 A45 Sig45 i45 k45 Hi45 Hk45 HP45 HSig45).
    + split.
      * exact (eq32_highdim_frobenius_gram_isometry
                 S32 N32 invN32 Phi32 M1_32 M2_32).
      * split.
        -- exact (eq34_two_phase_state_conditional_total_covariance
                    S34 p0 p1 mu0 mu1 W0 W1 i34 k34 Hprob).
        -- exact (eq37_markov_intra_batch_forward_backward_bridge_identity
                    B37 c_start h_step i37 j37).
Qed.
