From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0132_step10_closed_macro_evolution_and_symmetry :
  forall
    (D30 B30 : nat) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
    (D45 : nat) (P45 A_dyn45 Sigma45 : Mat) (i45 k45 : nat)
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M1_32 M2_32 : Mat)
    (S34 : nat) (p0_34 p1_34 : Vec)
    (mu0_34 mu1_34 : nat -> Vec) (W0_34 W1_34 : nat -> Mat)
    (i34 k34 : nat)
    (B37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat),
    (0 < B30)%nat ->
    (i30 < D30)%nat ->
    (k30 < D30)%nat ->
    (forall r s, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
    sumN S34 (fun s => p0_34 s + p1_34 s) = 1 ->
    (
      let B_r := INR B30 in
      let R_mat := mat_mul D30 P30 (mat_trans A30) in
      let APA := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) in
      let bbT := mat_outer bbar30 bbar30 in
      let I_p_A := mat_add mat_id A30 in
      let D_eff := fun r s => (1 / B_r) * (Q1_30 r s - bbT r s - APA r s) in
      P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
        (1 / B_r) * (Q1_30 i30 k30 - bbT i30 k30) +
        ((B_r - 1) / B_r) * APA i30 k30 =
      mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30
    ) /\
    (
      let B_r := INR B30 in
      let APA := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) in
      let bbT := mat_outer bbar30 bbar30 in
      let I_p_A := mat_add mat_id A30 in
      let D_eff := fun r s => (1 / B_r) * (Q1_30 r s - bbT r s - APA r s) in
      B30 = 1%nat ->
      mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
      P30 i30 k30 + mat_mul D30 P30 (mat_trans A30) i30 k30 +
        mat_mul D30 A30 P30 i30 k30 + Q1_30 i30 k30 - bbT i30 k30
    ) /\
    (
      let P_next := mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45)) Sigma45 in
      mat_trans P_next i45 k45 = P_next i45 k45
    ) /\
    (
      let cbar := fun r => sumN S34 (fun s => p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r) in
      sumN S34 (fun s => p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) +
                         p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) -
      cbar i34 * cbar k34 =
      sumN S34 (fun s => p0_34 s * (W0_34 s i34 k34 + (mu0_34 s i34 - cbar i34) * (mu0_34 s k34 - cbar k34)) +
                         p1_34 s * (W1_34 s i34 k34 + (mu1_34 s i34 - cbar i34) * (mu1_34 s k34 - cbar k34)))
    ) /\
    (
      let C_B := acc_prefix B37 h_step37 in
      (c_start37 i37 + C_B i37) * (c_start37 j37 + C_B j37) =
      c_start37 i37 * c_start37 j37 + c_start37 i37 * C_B j37 +
      C_B i37 * c_start37 j37 +
      sumN B37 (fun k => acc_prefix k h_step37 i37 * h_step37 k j37 +
                         h_step37 k i37 * acc_prefix k h_step37 j37 +
                         h_step37 k i37 * h_step37 k j37)
    ) /\
    (
      let P1 := span_cov S32 N32 inv_N32 Phi32 M1_32 in
      let P2 := span_cov S32 N32 inv_N32 Phi32 M2_32 in
      let K := gram_from_Phi N32 inv_N32 Phi32 in
      frob_inner N32 P1 P2 =
      sumN S32 (fun s1 =>
        sumN S32 (fun s2 =>
          sumN S32 (fun t1 =>
            sumN S32 (fun t2 =>
              K s1 t1 * M1_32 s1 s2 * K s2 t2 * M2_32 t1 t2))))
    ).
Proof.
  intros D30 B30 P30 A30 Q1_30 bbar30 i30 k30
         D45 P45 A_dyn45 Sigma45 i45 k45
         S32 N32 inv_N32 Phi32 M1_32 M2_32
         S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34
         B37 c_start37 h_step37 i37 j37
         H_B30 H_i30 H_k30 H_Psym30
         H_i45 H_k45 H_Psym45 H_Ssym45
         H_sum34.
  destruct
    (eq30_macroscopic_noise_covariance_evolution_equivalence
       D30 B30 P30 A30 Q1_30 bbar30 i30 k30
       H_B30 H_i30 H_k30 H_Psym30) as [H30a H30b].
  repeat match goal with |- _ /\ _ => split end.
  - exact H30a.
  - exact H30b.
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D45 P45 A_dyn45 Sigma45 i45 k45
             H_i45 H_k45 H_Psym45 H_Ssym45).
  - exact (eq34_two_phase_state_conditional_total_covariance
             S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34 H_sum34).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B37 c_start37 h_step37 i37 j37).
  - exact (eq32_highdim_frobenius_gram_isometry
             S32 N32 inv_N32 Phi32 M1_32 M2_32).
Qed.
