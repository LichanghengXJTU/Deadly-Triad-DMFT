From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0042_step10_closed_macro_evolution_and_symmetry :
  forall (D B S_cnt N : nat)
         (P A_dyn Q1 Sigma_step Phi M1 M2 : Mat)
         (bbar : Vec)
         (i k : nat)
         (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (h_step : nat -> Vec)
         (c_start : Vec)
         (inv_N : R),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (
      P i k +
      mat_mul D P (mat_trans A_dyn) i k +
      mat_trans (mat_mul D P (mat_trans A_dyn)) i k +
      (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k) +
      ((INR B - 1) / INR B) *
        (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn) i k)
      =
      mat_mul D (mat_mul D (mat_add mat_id A_dyn) P)
        (mat_trans (mat_add mat_id A_dyn)) i k +
      (1 / INR B) *
        (Q1 i k - mat_outer bbar bbar i k -
         mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn) i k)
    ) /\
    (
      B = 1%nat ->
      mat_mul D (mat_mul D (mat_add mat_id A_dyn) P)
        (mat_trans (mat_add mat_id A_dyn)) i k +
      (1 / INR B) *
        (Q1 i k - mat_outer bbar bbar i k -
         mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn) i k)
      =
      P i k +
      mat_mul D P (mat_trans A_dyn) i k +
      mat_mul D A_dyn P i k +
      Q1 i k - mat_outer bbar bbar i k
    ) /\
    (
      mat_trans
        (mat_add
          (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
          Sigma_step) i k
      =
      (mat_add
        (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
        Sigma_step) i k
    ) /\
    (
      sumN S_cnt
        (fun s =>
          p0 s * (W0 s i k + mu0 s i * mu0 s k) +
          p1 s * (W1 s i k + mu1 s i * mu1 s k))
      -
      (sumN S_cnt (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
      (sumN S_cnt (fun s => p0 s * mu0 s k + p1 s * mu1 s k))
      =
      sumN S_cnt
        (fun s =>
          p0 s *
            (W0 s i k +
             (mu0 s i -
              sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
             (mu0 s k -
              sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k))) +
          p1 s *
            (W1 s i k +
             (mu1 s i -
              sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
             (mu1 s k -
              sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k))))
    ) /\
    (
      (c_start i + acc_prefix B h_step i) *
      (c_start k + acc_prefix B h_step k)
      =
      c_start i * c_start k +
      c_start i * acc_prefix B h_step k +
      acc_prefix B h_step i * c_start k +
      sumN B
        (fun t =>
          acc_prefix t h_step i * h_step t k +
          h_step t i * acc_prefix t h_step k +
          h_step t i * h_step t k)
    ) /\
    (
      frob_inner N
        (span_cov S_cnt N inv_N Phi M1)
        (span_cov S_cnt N inv_N Phi M2)
      =
      sumN S_cnt
        (fun s1 =>
          sumN S_cnt
            (fun s2 =>
              sumN S_cnt
                (fun t1 =>
                  sumN S_cnt
                    (fun t2 =>
                      gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 *
                      gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2))))
    ).
Proof.
  intros D B S_cnt N P A_dyn Q1 Sigma_step Phi M1 M2
         bbar i k p0 p1 mu0 mu1 W0 W1 h_step c_start inv_N
         HB Hi Hk HP HSym Hp.
  repeat split.
  - destruct
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A_dyn Q1 bbar i k HB Hi Hk HP) as [H30a H30b].
    exact H30a.
  - intro HB1.
    destruct
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A_dyn Q1 bbar i k HB Hi Hk HP) as [H30a H30b].
    exact (H30b HB1).
  - exact
      (eq45_closed_canonical_covariance_lyapunov_symmetry
         D P A_dyn Sigma_step i k Hi Hk HP HSym).
  - exact
      (eq34_two_phase_state_conditional_total_covariance
         S_cnt p0 p1 mu0 mu1 W0 W1 i k Hp).
  - exact
      (eq37_markov_intra_batch_forward_backward_bridge_identity
         B c_start h_step i k).
  - exact
      (eq32_highdim_frobenius_gram_isometry
         S_cnt N inv_N Phi M1 M2).
Qed.
