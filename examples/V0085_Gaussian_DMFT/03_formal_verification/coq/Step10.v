From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0085_step10_closed_macro_evolution_and_symmetry :
  forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i30 k30 : nat)
    (D45 : nat) (P45 A_dyn45 Sigma45 : Mat) (i45 k45 : nat)
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M132 M232 : Mat)
    (S34 : nat) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : nat -> Vec)
    (W0_34 W1_34 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat),
    (0 < B)%nat ->
    (i30 < D)%nat -> (k30 < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (i45 < D45)%nat -> (k45 < D45)%nat ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
    sumN S34 (fun s => p0_34 s + p1_34 s) = 1 ->
    (
      P i30 k30 +
      mat_mul D P (mat_trans A) i30 k30 +
      mat_trans (mat_mul D P (mat_trans A)) i30 k30 +
      (1 / INR B) * (Q1 i30 k30 - mat_outer bbar bbar i30 k30) +
      ((INR B - 1) / INR B) *
        mat_mul D (mat_mul D A P) (mat_trans A) i30 k30
      =
      mat_mul D (mat_mul D (mat_add mat_id A) P)
        (mat_trans (mat_add mat_id A)) i30 k30 +
      (1 / INR B) *
        (Q1 i30 k30 - mat_outer bbar bbar i30 k30 -
         mat_mul D (mat_mul D A P) (mat_trans A) i30 k30)
    ) /\
    (
      B = 1%nat ->
      mat_mul D (mat_mul D (mat_add mat_id A) P)
        (mat_trans (mat_add mat_id A)) i30 k30 +
      (1 / INR B) *
        (Q1 i30 k30 - mat_outer bbar bbar i30 k30 -
         mat_mul D (mat_mul D A P) (mat_trans A) i30 k30)
      =
      P i30 k30 +
      mat_mul D P (mat_trans A) i30 k30 +
      mat_mul D A P i30 k30 +
      Q1 i30 k30 - mat_outer bbar bbar i30 k30
    ) /\
    (
      mat_trans
        (mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45))
                 Sigma45) i45 k45
      =
      mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45))
              Sigma45 i45 k45
    ) /\
    (
      sumN S34 (fun s =>
        p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) +
        p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34))
      -
      (sumN S34 (fun s => p0_34 s * mu0_34 s i34 + p1_34 s * mu1_34 s i34)) *
      (sumN S34 (fun s => p0_34 s * mu0_34 s k34 + p1_34 s * mu1_34 s k34))
      =
      sumN S34 (fun s =>
        p0_34 s * (W0_34 s i34 k34 +
          (mu0_34 s i34 -
           sumN S34 (fun u => p0_34 u * mu0_34 u i34 + p1_34 u * mu1_34 u i34)) *
          (mu0_34 s k34 -
           sumN S34 (fun u => p0_34 u * mu0_34 u k34 + p1_34 u * mu1_34 u k34))) +
        p1_34 s * (W1_34 s i34 k34 +
          (mu1_34 s i34 -
           sumN S34 (fun u => p0_34 u * mu0_34 u i34 + p1_34 u * mu1_34 u i34)) *
          (mu1_34 s k34 -
           sumN S34 (fun u => p0_34 u * mu0_34 u k34 + p1_34 u * mu1_34 u k34))))
    ) /\
    (
      (c_start37 i37 + acc_prefix B37 h_step37 i37) *
      (c_start37 j37 + acc_prefix B37 h_step37 j37)
      =
      c_start37 i37 * c_start37 j37 +
      c_start37 i37 * acc_prefix B37 h_step37 j37 +
      acc_prefix B37 h_step37 i37 * c_start37 j37 +
      sumN B37 (fun k =>
        acc_prefix k h_step37 i37 * h_step37 k j37 +
        h_step37 k i37 * acc_prefix k h_step37 j37 +
        h_step37 k i37 * h_step37 k j37)
    ) /\
    (
      frob_inner N32 (span_cov S32 N32 inv_N32 Phi32 M132)
                     (span_cov S32 N32 inv_N32 Phi32 M232)
      =
      sumN S32 (fun s1 =>
        sumN S32 (fun s2 =>
          sumN S32 (fun t1 =>
            sumN S32 (fun t2 =>
              gram_from_Phi N32 inv_N32 Phi32 s1 t1 *
              M132 s1 s2 *
              gram_from_Phi N32 inv_N32 Phi32 s2 t2 *
              M232 t1 t2))))
    ).
Proof.
  intros D B P A Q1 bbar i30 k30
         D45 P45 A_dyn45 Sigma45 i45 k45
         S32 N32 inv_N32 Phi32 M132 M232
         S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34
         B37 c_start37 h_step37 i37 j37
         H_B H_i30 H_k30 H_P30 H_i45 H_k45 H_P45 H_S45 H_sum34.
  pose proof
    (eq30_macroscopic_noise_covariance_evolution_equivalence
       D B P A Q1 bbar i30 k30 H_B H_i30 H_k30 H_P30) as H30.
  destruct H30 as [H30a H30b].
  repeat match goal with |- _ /\ _ => split end.
  - exact H30a.
  - exact H30b.
  - exact
      (eq45_closed_canonical_covariance_lyapunov_symmetry
         D45 P45 A_dyn45 Sigma45 i45 k45 H_i45 H_k45 H_P45 H_S45).
  - exact
      (eq34_two_phase_state_conditional_total_covariance
         S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34 H_sum34).
  - exact
      (eq37_markov_intra_batch_forward_backward_bridge_identity
         B37 c_start37 h_step37 i37 j37).
  - exact
      (eq32_highdim_frobenius_gram_isometry
         S32 N32 inv_N32 Phi32 M132 M232).
Qed.
