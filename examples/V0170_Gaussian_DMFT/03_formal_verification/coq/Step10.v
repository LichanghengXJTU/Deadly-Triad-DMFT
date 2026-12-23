From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0170_step10_closed_macro_evolution_and_symmetry :
  forall
    (D30 B30 : nat) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
    (D45 : nat) (P45 A_dyn45 Sigma45 : Mat) (i45 k45 : nat)
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M1_32 M2_32 : Mat)
    (S34 : nat) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : nat -> Vec)
    (W0_34 W1_34 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat),
    (0 < B30)%nat ->
    (i30 < D30)%nat ->
    (k30 < D30)%nat ->
    (forall r s : nat, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s : nat, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s : nat, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
    sumN S34 (fun s => p0_34 s + p1_34 s) = 1 ->
    (
      (
        P30 i30 k30
        + mat_mul D30 P30 (mat_trans A30) i30 k30
        + mat_trans (mat_mul D30 P30 (mat_trans A30)) i30 k30
        + (1 / INR B30) * (Q1_30 i30 k30 - (mat_outer bbar30 bbar30) i30 k30)
        + ((INR B30 - 1) / INR B30) *
            (mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
        =
        mat_mul D30 (mat_mul D30 (mat_add mat_id A30) P30)
          (mat_trans (mat_add mat_id A30)) i30 k30
        + (1 / INR B30) *
            (Q1_30 i30 k30 - (mat_outer bbar30 bbar30) i30 k30
              - mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
      ) /\
      (
        B30 = 1%nat ->
        mat_mul D30 (mat_mul D30 (mat_add mat_id A30) P30)
          (mat_trans (mat_add mat_id A30)) i30 k30
        + (1 / INR B30) *
            (Q1_30 i30 k30 - (mat_outer bbar30 bbar30) i30 k30
              - mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
        =
        P30 i30 k30
        + mat_mul D30 P30 (mat_trans A30) i30 k30
        + mat_mul D30 A30 P30 i30 k30
        + Q1_30 i30 k30
        - (mat_outer bbar30 bbar30) i30 k30
      )
    ) /\
    (
      mat_trans
        (mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45))
                 Sigma45) i45 k45
      =
      (mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45))
               Sigma45) i45 k45
    ) /\
    (
      sumN S34 (fun s : nat =>
        p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34)
        + p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34))
      - (sumN S34 (fun s : nat =>
           p0_34 s * mu0_34 s i34 + p1_34 s * mu1_34 s i34))
        * (sumN S34 (fun s : nat =>
           p0_34 s * mu0_34 s k34 + p1_34 s * mu1_34 s k34))
      =
      sumN S34 (fun s : nat =>
        p0_34 s *
          (W0_34 s i34 k34
            + (mu0_34 s i34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t i34 + p1_34 t * mu1_34 t i34))
              * (mu0_34 s k34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t k34 + p1_34 t * mu1_34 t k34)))
        + p1_34 s *
          (W1_34 s i34 k34
            + (mu1_34 s i34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t i34 + p1_34 t * mu1_34 t i34))
              * (mu1_34 s k34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t k34 + p1_34 t * mu1_34 t k34))))
    ) /\
    (
      (c_start37 i37 + acc_prefix B37 h_step37 i37)
        * (c_start37 j37 + acc_prefix B37 h_step37 j37)
      =
      c_start37 i37 * c_start37 j37
      + c_start37 i37 * acc_prefix B37 h_step37 j37
      + acc_prefix B37 h_step37 i37 * c_start37 j37
      + sumN B37 (fun k : nat =>
          acc_prefix k h_step37 i37 * h_step37 k j37
          + h_step37 k i37 * acc_prefix k h_step37 j37
          + h_step37 k i37 * h_step37 k j37)
    ) /\
    (
      frob_inner N32
        (span_cov S32 N32 inv_N32 Phi32 M1_32)
        (span_cov S32 N32 inv_N32 Phi32 M2_32)
      =
      sumN S32 (fun s1 : nat =>
        sumN S32 (fun s2 : nat =>
          sumN S32 (fun t1 : nat =>
            sumN S32 (fun t2 : nat =>
              gram_from_Phi N32 inv_N32 Phi32 s1 t1
              * M1_32 s1 s2
              * gram_from_Phi N32 inv_N32 Phi32 s2 t2
              * M2_32 t1 t2))))
    ).
Proof.
  intros D30 B30 P30 A30 Q1_30 bbar30 i30 k30
         D45 P45 A_dyn45 Sigma45 i45 k45
         S32 N32 inv_N32 Phi32 M1_32 M2_32
         S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34
         B37 c_start37 h_step37 i37 j37
         HB30 Hi30 Hk30 HP30 Hi45 Hk45 HP45 HS45 Hsum34.
  pose proof (eq30_macroscopic_noise_covariance_evolution_equivalence
                D30 B30 P30 A30 Q1_30 bbar30 i30 k30
                HB30 Hi30 Hk30 HP30) as H30.
  cbv beta zeta in H30.
  destruct H30 as [H30a H30b].
  pose proof (eq45_closed_canonical_covariance_lyapunov_symmetry
                D45 P45 A_dyn45 Sigma45 i45 k45
                Hi45 Hk45 HP45 HS45) as H45.
  pose proof (eq34_two_phase_state_conditional_total_covariance
                S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34
                Hsum34) as H34.
  pose proof (eq37_markov_intra_batch_forward_backward_bridge_identity
                B37 c_start37 h_step37 i37 j37) as H37.
  pose proof (eq32_highdim_frobenius_gram_isometry
                S32 N32 inv_N32 Phi32 M1_32 M2_32) as H32.
  repeat match goal with |- _ /\ _ => split end.
  - exact H30a.
  - exact H30b.
  - exact H45.
  - exact H34.
  - exact H37.
  - exact H32.
Qed.
