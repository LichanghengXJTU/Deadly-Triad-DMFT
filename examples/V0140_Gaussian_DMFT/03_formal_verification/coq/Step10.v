From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0140_step10_closed_macro_evolution_and_symmetry :
  forall (D B S_cnt N : nat) (P A Q1 A_dyn Sigma_step : Mat) (bbar : Vec)
         (i k : nat) (Phi M1 M2 : Mat) (inv_N : R)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (c_start : Vec) (h_step : nat -> Vec) (j : nat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s : nat, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (
      (P i k
       + mat_mul D P (mat_trans A) i k
       + mat_trans (mat_mul D P (mat_trans A)) i k
       + (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k)
       + ((INR B - 1) / INR B) * (mat_mul D (mat_mul D A P) (mat_trans A) i k)
       = mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k
         + (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k
                          - mat_mul D (mat_mul D A P) (mat_trans A) i k))
      /\
      ((B = 1%nat) ->
        mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k
        + (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k
                         - mat_mul D (mat_mul D A P) (mat_trans A) i k)
        = P i k + mat_mul D P (mat_trans A) i k
          + mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k)
    )
    /\
    (
      mat_trans (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step) i k
      = mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step i k
    )
    /\
    (
      frob_inner N (span_cov S_cnt N inv_N Phi M1) (span_cov S_cnt N inv_N Phi M2)
      = sumN S_cnt (fun s1 =>
          sumN S_cnt (fun s2 =>
            sumN S_cnt (fun t1 =>
              sumN S_cnt (fun t2 =>
                gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2
                * gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2))))
    )
    /\
    (
      let cbar := fun r : nat =>
        sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
      sumN S_cnt (fun s =>
        p0 s * (W0 s i k + mu0 s i * mu0 s k)
        + p1 s * (W1 s i k + mu1 s i * mu1 s k))
      - cbar i * cbar k
      = sumN S_cnt (fun s =>
          p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k))
          + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))
    )
    /\
    (
      (c_start i + acc_prefix B h_step i) * (c_start j + acc_prefix B h_step j)
      = c_start i * c_start j
        + c_start i * acc_prefix B h_step j
        + acc_prefix B h_step i * c_start j
        + sumN B (fun k0 =>
            acc_prefix k0 h_step i * h_step k0 j
            + h_step k0 i * acc_prefix k0 h_step j
            + h_step k0 i * h_step k0 j)
    ).
Proof.
  intros D B S_cnt N P A Q1 A_dyn Sigma_step bbar i k Phi M1 M2 inv_N
         p0 p1 mu0 mu1 W0 W1 c_start h_step j
         HB Hi Hk HP_sym HSigma_sym Hsum.
  pose proof (eq30_macroscopic_noise_covariance_evolution_equivalence
                D B P A Q1 bbar i k HB Hi Hk HP_sym) as H30.
  cbv zeta in H30.
  destruct H30 as [H30a H30b].
  assert (H45 :
    mat_trans (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step) i k
    = mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step i k).
  { exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D P A_dyn Sigma_step i k Hi Hk HP_sym HSigma_sym). }
  assert (H32 :
    frob_inner N (span_cov S_cnt N inv_N Phi M1) (span_cov S_cnt N inv_N Phi M2)
    = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
        gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 *
        gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2))))).
  { exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2). }
  assert (H34 :
    let cbar := fun r : nat => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
    sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k)
                         + p1 s * (W1 s i k + mu1 s i * mu1 s k))
    - cbar i * cbar k
    = sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k))
                         + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))).
  { exact (eq34_two_phase_state_conditional_total_covariance
             S_cnt p0 p1 mu0 mu1 W0 W1 i k Hsum). }
  assert (H37 :
    (c_start i + acc_prefix B h_step i) * (c_start j + acc_prefix B h_step j)
    = c_start i * c_start j + c_start i * acc_prefix B h_step j
      + acc_prefix B h_step i * c_start j
      + sumN B (fun k0 => acc_prefix k0 h_step i * h_step k0 j
                         + h_step k0 i * acc_prefix k0 h_step j
                         + h_step k0 i * h_step k0 j)).
  { exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B c_start h_step i j). }
  repeat match goal with |- _ /\ _ => split end.
  - exact H30a.
  - exact H30b.
  - exact H45.
  - exact H32.
  - exact H34.
  - exact H37.
Qed.
