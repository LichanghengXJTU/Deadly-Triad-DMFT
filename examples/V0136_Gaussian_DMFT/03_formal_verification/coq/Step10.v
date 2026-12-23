From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0136_step10_closed_macro_evolution_and_symmetry :
  forall (D B30 : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
         (A_dyn Sigma_step : Mat)
         (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat)
         (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (j : nat)
         (HB : (0 < B30)%nat)
         (Hi : (i < D)%nat)
         (Hk : (k < D)%nat)
         (HP : forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r)
         (HSigma : forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r)
         (Hsum : sumN S34 (fun s => p0 s + p1 s) = 1),
    (
      P i k + mat_mul D P (mat_trans A) i k +
      mat_trans (mat_mul D P (mat_trans A)) i k +
      (1 / INR B30) * (Q1 i k - mat_outer bbar bbar i k) +
      ((INR B30 - 1) / INR B30) *
        (mat_mul D (mat_mul D A P) (mat_trans A) i k) =
      mat_mul D (mat_mul D (mat_add mat_id A) P)
        (mat_trans (mat_add mat_id A)) i k +
      (1 / INR B30) * (Q1 i k - mat_outer bbar bbar i k -
        mat_mul D (mat_mul D A P) (mat_trans A) i k)
    ) /\
    (
      B30 = 1%nat ->
      mat_mul D (mat_mul D (mat_add mat_id A) P)
        (mat_trans (mat_add mat_id A)) i k +
      (1 / INR B30) * (Q1 i k - mat_outer bbar bbar i k -
        mat_mul D (mat_mul D A P) (mat_trans A) i k) =
      P i k + mat_mul D P (mat_trans A) i k +
      mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k
    ) /\
    (
      mat_trans
        (mat_add
          (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
          Sigma_step) i k =
      (mat_add
         (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
         Sigma_step) i k
    ) /\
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
    ) /\
    (
      sumN S34 (fun s =>
        p0 s * (W0 s i k + mu0 s i * mu0 s k) +
        p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
      ((sumN S34 (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
       (sumN S34 (fun s => p0 s * mu0 s k + p1 s * mu1 s k)))
      =
      sumN S34 (fun s =>
        p0 s * (W0 s i k +
          (mu0 s i - sumN S34 (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
          (mu0 s k - sumN S34 (fun s => p0 s * mu0 s k + p1 s * mu1 s k))) +
        p1 s * (W1 s i k +
          (mu1 s i - sumN S34 (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
          (mu1 s k - sumN S34 (fun s => p0 s * mu0 s k + p1 s * mu1 s k))))
    ) /\
    (
      (c_start i + acc_prefix B37 h_step i) *
      (c_start j + acc_prefix B37 h_step j) =
      c_start i * c_start j +
      c_start i * acc_prefix B37 h_step j +
      acc_prefix B37 h_step i * c_start j +
      sumN B37 (fun k =>
        acc_prefix k h_step i * h_step k j +
        h_step k i * acc_prefix k h_step j +
        h_step k i * h_step k j)
    ).
Proof.
  intros D B30 P A Q1 bbar i k A_dyn Sigma_step S_cnt N inv_N Phi M1 M2
         S34 p0 p1 mu0 mu1 W0 W1 B37 c_start h_step j
         HB Hi Hk HP HSigma Hsum.
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 (eq30_macroscopic_noise_covariance_evolution_equivalence D B30 P A Q1 bbar i k HB Hi Hk HP)).
  - exact (proj2 (eq30_macroscopic_noise_covariance_evolution_equivalence D B30 P A Q1 bbar i k HB Hi Hk HP)).
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry D P A_dyn Sigma_step i k Hi Hk HP HSigma).
  - exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2).
  - exact (eq34_two_phase_state_conditional_total_covariance S34 p0 p1 mu0 mu1 W0 W1 i k Hsum).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity B37 c_start h_step i j).
Qed.
