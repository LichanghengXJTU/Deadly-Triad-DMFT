From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0226_step10_closed_macro_evolution_and_symmetry :
  forall (D B : nat) (Pmat Amat Q1mat : Mat) (bbar : Vec) (i k j : nat)
         (Adyn Sigmamat : Mat)
         (S_cnt N : nat) (inv_N : R) (Phi M1mat M2mat : Mat)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (c_start : Vec) (h_step : nat -> Vec),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Pmat r s = Pmat s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigmamat r s = Sigmamat s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (Pmat i k + mat_mul D Pmat (mat_trans Amat) i k +
     mat_trans (mat_mul D Pmat (mat_trans Amat)) i k +
     (1 / INR B) * (Q1mat i k - mat_outer bbar bbar i k) +
     ((INR B - 1) / INR B) * mat_mul D (mat_mul D Amat Pmat) (mat_trans Amat) i k =
     mat_mul D (mat_mul D (mat_add mat_id Amat) Pmat) (mat_trans (mat_add mat_id Amat)) i k +
     (1 / INR B) *
     (Q1mat i k - mat_outer bbar bbar i k -
      mat_mul D (mat_mul D Amat Pmat) (mat_trans Amat) i k))
    /\
    (B = 1%nat ->
     mat_mul D (mat_mul D (mat_add mat_id Amat) Pmat) (mat_trans (mat_add mat_id Amat)) i k +
     (1 / INR B) *
     (Q1mat i k - mat_outer bbar bbar i k -
      mat_mul D (mat_mul D Amat Pmat) (mat_trans Amat) i k) =
     Pmat i k + mat_mul D Pmat (mat_trans Amat) i k +
     mat_mul D Amat Pmat i k + Q1mat i k - mat_outer bbar bbar i k)
    /\
    (mat_trans (mat_add (mat_mul D (mat_mul D Adyn Pmat) (mat_trans Adyn)) Sigmamat) i k =
     mat_add (mat_mul D (mat_mul D Adyn Pmat) (mat_trans Adyn)) Sigmamat i k)
    /\
    (sumN S_cnt
       (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
                 p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
     (sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
     (sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k)) =
     sumN S_cnt
       (fun s =>
          p0 s * (W0 s i k +
                  (mu0 s i - sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
                  (mu0 s k - sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k))) +
          p1 s * (W1 s i k +
                  (mu1 s i - sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
                  (mu1 s k - sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k)))))
    /\
    ((c_start i + acc_prefix B h_step i) * (c_start j + acc_prefix B h_step j) =
     c_start i * c_start j + c_start i * acc_prefix B h_step j +
     acc_prefix B h_step i * c_start j +
     sumN B
       (fun t =>
          acc_prefix t h_step i * h_step t j +
          h_step t i * acc_prefix t h_step j + h_step t i * h_step t j))
    /\
    (frob_inner N (span_cov S_cnt N inv_N Phi M1mat) (span_cov S_cnt N inv_N Phi M2mat) =
     sumN S_cnt
       (fun s1 =>
          sumN S_cnt
            (fun s2 =>
               sumN S_cnt
                 (fun t1 =>
                    sumN S_cnt
                      (fun t2 =>
                         gram_from_Phi N inv_N Phi s1 t1 * M1mat s1 s2 *
                         gram_from_Phi N inv_N Phi s2 t2 * M2mat t1 t2))))).
Proof.
  intros D B Pmat Amat Q1mat bbar i k j Adyn Sigmamat S_cnt N inv_N Phi M1mat M2mat p0 p1 mu0 mu1 W0 W1 c_start h_step HB Hi Hk HsymP Hsig Hsum.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - pose proof (eq30_macroscopic_noise_covariance_evolution_equivalence D B Pmat Amat Q1mat bbar i k HB Hi Hk HsymP) as H30.
    destruct H30 as [H30a _].
    exact H30a.
  - pose proof (eq30_macroscopic_noise_covariance_evolution_equivalence D B Pmat Amat Q1mat bbar i k HB Hi Hk HsymP) as H30.
    destruct H30 as [_ H30b].
    exact H30b.
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry D Pmat Adyn Sigmamat i k Hi Hk HsymP Hsig).
  - exact (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k Hsum).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i j).
  - exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1mat M2mat).
Qed.
