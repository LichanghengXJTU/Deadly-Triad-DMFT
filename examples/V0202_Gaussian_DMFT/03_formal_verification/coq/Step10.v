From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0202_step10_closed_macro_evolution_and_symmetry :
  forall (D30 B30 : nat) (P30 A30 Q30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
         (D45 : nat) (P45 A45 Sigma45 : Mat) (i45 k45 : nat)
         (S32 N32 : nat) (inv_N : R) (Phi32 M1 M2 : Mat)
         (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i34 k34 : nat)
         (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
  (0 < B30)%nat ->
  (i30 < D30)%nat ->
  (k30 < D30)%nat ->
  (forall r s, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
  (i45 < D45)%nat ->
  (k45 < D45)%nat ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
  sumN S34 (fun s => p0 s + p1 s) = 1 ->
  (P30 i30 k30 +
   mat_mul D30 P30 (mat_trans A30) i30 k30 +
   mat_trans (mat_mul D30 P30 (mat_trans A30)) i30 k30 +
   (1 / INR B30) * (Q30 i30 k30 - mat_outer bbar30 bbar30 i30 k30) +
   ((INR B30 - 1) / INR B30) *
     (mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
   =
   mat_mul D30 (mat_mul D30 (mat_add mat_id A30) P30)
     (mat_trans (mat_add mat_id A30)) i30 k30 +
   (1 / INR B30) *
     (Q30 i30 k30 - mat_outer bbar30 bbar30 i30 k30 -
      mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)) /\
  (B30 = 1%nat ->
   mat_mul D30 (mat_mul D30 (mat_add mat_id A30) P30)
     (mat_trans (mat_add mat_id A30)) i30 k30 +
   (1 / INR B30) *
     (Q30 i30 k30 - mat_outer bbar30 bbar30 i30 k30 -
      mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
   =
   P30 i30 k30 +
   mat_mul D30 P30 (mat_trans A30) i30 k30 +
   mat_mul D30 A30 P30 i30 k30 +
   Q30 i30 k30 - mat_outer bbar30 bbar30 i30 k30) /\
  (mat_trans
     (mat_add
        (mat_mul D45 (mat_mul D45 A45 P45) (mat_trans A45))
        Sigma45) i45 k45
   =
   mat_add
     (mat_mul D45 (mat_mul D45 A45 P45) (mat_trans A45))
     Sigma45 i45 k45) /\
  (sumN S34
     (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
               p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34))
   - (sumN S34 (fun s => p0 s * mu0 s i34 + p1 s * mu1 s i34)) *
     (sumN S34 (fun s => p0 s * mu0 s k34 + p1 s * mu1 s k34))
   =
   sumN S34
     (fun s =>
        p0 s *
          (W0 s i34 k34 +
           (mu0 s i34 - sumN S34 (fun u => p0 u * mu0 u i34 + p1 u * mu1 u i34)) *
           (mu0 s k34 - sumN S34 (fun u => p0 u * mu0 u k34 + p1 u * mu1 u k34))) +
        p1 s *
          (W1 s i34 k34 +
           (mu1 s i34 - sumN S34 (fun u => p0 u * mu0 u i34 + p1 u * mu1 u i34)) *
           (mu1 s k34 - sumN S34 (fun u => p0 u * mu0 u k34 + p1 u * mu1 u k34))))) /\
  ((c_start i37 + acc_prefix B37 h_step i37) *
   (c_start j37 + acc_prefix B37 h_step j37)
   =
   c_start i37 * c_start j37 +
   c_start i37 * acc_prefix B37 h_step j37 +
   acc_prefix B37 h_step i37 * c_start j37 +
   sumN B37
     (fun k =>
        acc_prefix k h_step i37 * h_step k j37 +
        h_step k i37 * acc_prefix k h_step j37 +
        h_step k i37 * h_step k j37)) /\
  (frob_inner N32
     (span_cov S32 N32 inv_N Phi32 M1)
     (span_cov S32 N32 inv_N Phi32 M2)
   =
   sumN S32
     (fun s1 =>
        sumN S32
          (fun s2 =>
             sumN S32
               (fun t1 =>
                  sumN S32
                    (fun t2 =>
                       (gram_from_Phi N32 inv_N Phi32) s1 t1 *
                       M1 s1 s2 *
                       (gram_from_Phi N32 inv_N Phi32) s2 t2 *
                       M2 t1 t2))))).
Proof.
  intros D30 B30 P30 A30 Q30 bbar30 i30 k30
         D45 P45 A45 Sigma45 i45 k45
         S32 N32 inv_N Phi32 M1 M2
         S34 p0 p1 mu0 mu1 W0 W1 i34 k34
         B37 c_start h_step i37 j37
         HB30 Hi30 Hk30 HP30sym
         Hi45 Hk45 HP45sym HSigma45sym Hsum34.
  repeat match goal with
         |- _ /\ _ => split
         end.
  - assert (H30 := eq30_macroscopic_noise_covariance_evolution_equivalence
                     D30 B30 P30 A30 Q30 bbar30 i30 k30
                     HB30 Hi30 Hk30 HP30sym).
    cbv zeta in H30.
    destruct H30 as [H30a H30b].
    exact H30a.
  - assert (H30 := eq30_macroscopic_noise_covariance_evolution_equivalence
                     D30 B30 P30 A30 Q30 bbar30 i30 k30
                     HB30 Hi30 Hk30 HP30sym).
    cbv zeta in H30.
    destruct H30 as [H30a H30b].
    exact H30b.
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D45 P45 A45 Sigma45 i45 k45
             Hi45 Hk45 HP45sym HSigma45sym).
  - exact (eq34_two_phase_state_conditional_total_covariance
             S34 p0 p1 mu0 mu1 W0 W1 i34 k34 Hsum34).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B37 c_start h_step i37 j37).
  - exact (eq32_highdim_frobenius_gram_isometry
             S32 N32 inv_N Phi32 M1 M2).
Qed.
