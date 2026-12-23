From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0160_step10_closed_macro_evolution_and_symmetry :
  forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
         (A_dyn Sigma_step : Mat)
         (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (B37 : nat) (c_start : Vec) (h_step : nat -> Vec),
    (0 < B)%nat ->
    (i < D)%nat -> (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (
      (
        P i k + mat_mul D P (mat_trans A) i k +
        mat_trans (mat_mul D P (mat_trans A)) i k +
        (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k) +
        ((INR B - 1) / INR B) *
          (mat_mul D (mat_mul D A P) (mat_trans A) i k)
        =
        mat_mul D (mat_mul D (mat_add mat_id A) P)
          (mat_trans (mat_add mat_id A)) i k +
        (1 / INR B) *
          (Q1 i k - mat_outer bbar bbar i k -
           mat_mul D (mat_mul D A P) (mat_trans A) i k)
      ) /\
      (
        B = 1%nat ->
        mat_mul D (mat_mul D (mat_add mat_id A) P)
          (mat_trans (mat_add mat_id A)) i k +
        (1 / INR B) *
          (Q1 i k - mat_outer bbar bbar i k -
           mat_mul D (mat_mul D A P) (mat_trans A) i k)
        =
        P i k + mat_mul D P (mat_trans A) i k +
        mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k
      )
    ) /\
    (
      mat_trans
        (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
                 Sigma_step) i k
      =
      mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
              Sigma_step i k
    ) /\
    (
      let P1 := span_cov S_cnt N inv_N Phi M1 in
      let P2 := span_cov S_cnt N inv_N Phi M2 in
      let K := gram_from_Phi N inv_N Phi in
      frob_inner N P1 P2 =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))
    ) /\
    (
      let cbar := fun r =>
        sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
      sumN S_cnt (fun s =>
        p0 s * (W0 s i k + mu0 s i * mu0 s k) +
        p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
      sumN S_cnt (fun s =>
        p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
        p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))
    ) /\
    (
      let C_B := acc_prefix B37 h_step in
      (c_start i + C_B i) * (c_start k + C_B k) =
      c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
      sumN B37 (fun m =>
        acc_prefix m h_step i * h_step m k +
        h_step m i * acc_prefix m h_step k +
        h_step m i * h_step m k)
    ).
Proof.
  intros D B P A Q1 bbar i k A_dyn Sigma_step S_cnt N inv_N Phi M1 M2
         p0 p1 mu0 mu1 W0 W1 B37 c_start h_step
         HB Hi Hk HP_sym HSigma_sym Hprob.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - pose proof
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A Q1 bbar i k HB Hi Hk HP_sym) as H30.
    cbv beta zeta in H30.
    exact (proj1 H30).
  - intro HB1.
    pose proof
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A Q1 bbar i k HB Hi Hk HP_sym) as H30.
    cbv beta zeta in H30.
    exact (proj2 H30 HB1).
  - apply (eq45_closed_canonical_covariance_lyapunov_symmetry
             D P A_dyn Sigma_step i k Hi Hk HP_sym HSigma_sym).
  - apply (eq32_highdim_frobenius_gram_isometry
             S_cnt N inv_N Phi M1 M2).
  - apply (eq34_two_phase_state_conditional_total_covariance
             S_cnt p0 p1 mu0 mu1 W0 W1 i k Hprob).
  - apply (eq37_markov_intra_batch_forward_backward_bridge_identity
             B37 c_start h_step i k).
Qed.
