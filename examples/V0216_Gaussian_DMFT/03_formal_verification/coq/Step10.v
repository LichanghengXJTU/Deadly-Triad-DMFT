From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0216_step10_closed_macro_evolution_and_symmetry :
  forall (D B S_cnt N : nat)
         (P A_dyn Sigma_step Q1 : Mat)
         (bbar : Vec)
         (i j : nat)
         (inv_N : R)
         (Phi M1 M2 : Mat)
         (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (c_start : Vec)
         (h_step : nat -> Vec),
    (0 < B)%nat ->
    (i < D)%nat ->
    (j < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (
      (P i j + mat_mul D P (mat_trans A_dyn) i j +
         mat_trans (mat_mul D P (mat_trans A_dyn)) i j +
         (1 / INR B) * (Q1 i j - (mat_outer bbar bbar) i j) +
         ((INR B - 1) / INR B) *
           (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) i j =
       mat_mul D (mat_mul D (mat_add mat_id A_dyn) P)
         (mat_trans (mat_add mat_id A_dyn)) i j +
       (1 / INR B) *
         (Q1 i j - (mat_outer bbar bbar) i j -
          (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) i j))
      /\
      (B = 1%nat ->
       mat_mul D (mat_mul D (mat_add mat_id A_dyn) P)
         (mat_trans (mat_add mat_id A_dyn)) i j +
       (1 / INR B) *
         (Q1 i j - (mat_outer bbar bbar) i j -
          (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) i j) =
       P i j + mat_mul D P (mat_trans A_dyn) i j +
       mat_mul D A_dyn P i j + Q1 i j - (mat_outer bbar bbar) i j)
    )
    /\
    (
      mat_trans
        (mat_add
           (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
           Sigma_step) i j =
      mat_add
        (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
        Sigma_step i j
    )
    /\
    (
      frob_inner N
        (span_cov S_cnt N inv_N Phi M1)
        (span_cov S_cnt N inv_N Phi M2) =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              gram_from_Phi N inv_N Phi s1 t1 *
              M1 s1 s2 *
              gram_from_Phi N inv_N Phi s2 t2 *
              M2 t1 t2))))
    )
    /\
    (
      sumN S_cnt (fun s =>
        p0 s * (W0 s i j + mu0 s i * mu0 s j) +
        p1 s * (W1 s i j + mu1 s i * mu1 s j)) -
      (sumN S_cnt (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
      (sumN S_cnt (fun s => p0 s * mu0 s j + p1 s * mu1 s j)) =
      sumN S_cnt (fun s =>
        p0 s *
          (W0 s i j +
           (mu0 s i -
            sumN S_cnt (fun s0 => p0 s0 * mu0 s0 i + p1 s0 * mu1 s0 i)) *
           (mu0 s j -
            sumN S_cnt (fun s0 => p0 s0 * mu0 s0 j + p1 s0 * mu1 s0 j))) +
        p1 s *
          (W1 s i j +
           (mu1 s i -
            sumN S_cnt (fun s0 => p0 s0 * mu0 s0 i + p1 s0 * mu1 s0 i)) *
           (mu1 s j -
            sumN S_cnt (fun s0 => p0 s0 * mu0 s0 j + p1 s0 * mu1 s0 j))))
    )
    /\
    (
      (c_start i + acc_prefix B h_step i) *
      (c_start j + acc_prefix B h_step j) =
      c_start i * c_start j +
      c_start i * acc_prefix B h_step j +
      acc_prefix B h_step i * c_start j +
      sumN B (fun t =>
        acc_prefix t h_step i * h_step t j +
        h_step t i * acc_prefix t h_step j +
        h_step t i * h_step t j)
    ).
Proof.
  intros D B S_cnt N P A_dyn Sigma_step Q1 bbar i j inv_N Phi M1 M2
         p0 p1 mu0 mu1 W0 W1 c_start h_step
         Hpos Hi Hj HP_sym HSigma_sym Hsum.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - pose proof
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A_dyn Q1 bbar i j Hpos Hi Hj HP_sym) as H30.
    cbv beta zeta in H30.
    exact (proj1 H30).
  - pose proof
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A_dyn Q1 bbar i j Hpos Hi Hj HP_sym) as H30.
    cbv beta zeta in H30.
    exact (proj2 H30).
  - pose proof
      (eq45_closed_canonical_covariance_lyapunov_symmetry
         D P A_dyn Sigma_step i j Hi Hj HP_sym HSigma_sym) as H45.
    cbv beta zeta in H45.
    exact H45.
  - pose proof
      (eq32_highdim_frobenius_gram_isometry
         S_cnt N inv_N Phi M1 M2) as H32.
    cbv beta zeta in H32.
    exact H32.
  - pose proof
      (eq34_two_phase_state_conditional_total_covariance
         S_cnt p0 p1 mu0 mu1 W0 W1 i j Hsum) as H34.
    cbv beta zeta in H34.
    exact H34.
  - pose proof
      (eq37_markov_intra_batch_forward_backward_bridge_identity
         B c_start h_step i j) as H37.
    cbv beta zeta in H37.
    exact H37.
Qed.
