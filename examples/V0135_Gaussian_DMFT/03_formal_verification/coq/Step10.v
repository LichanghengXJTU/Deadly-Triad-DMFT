From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0135_step10_closed_macro_evolution_and_symmetry :
  forall
    (D B : nat) (Pmat A Q1 : Mat) (bbar : Vec) (i k : nat)
    (P45 A45 Sigma45 : Mat) (i45 k45 : nat)
    (S_cnt : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
    (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat)
    (S32 N : nat) (inv_N : R) (Phi M1 M2 : Mat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Pmat r s = Pmat s r) ->
    (i45 < D)%nat ->
    (k45 < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma45 r s = Sigma45 s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (Pmat i k +
       mat_mul D Pmat (mat_trans A) i k +
       mat_trans (mat_mul D Pmat (mat_trans A)) i k +
       (1 / INR B) * (Q1 i k - (mat_outer bbar bbar) i k) +
       ((INR B - 1) / INR B) *
         (mat_mul D (mat_mul D A Pmat) (mat_trans A) i k) =
     mat_mul D (mat_mul D (mat_add mat_id A) Pmat)
       (mat_trans (mat_add mat_id A)) i k +
     (1 / INR B) *
       (Q1 i k - (mat_outer bbar bbar) i k -
        mat_mul D (mat_mul D A Pmat) (mat_trans A) i k)) /\
    (B = 1%nat ->
     mat_mul D (mat_mul D (mat_add mat_id A) Pmat)
       (mat_trans (mat_add mat_id A)) i k +
     (1 / INR B) *
       (Q1 i k - (mat_outer bbar bbar) i k -
        mat_mul D (mat_mul D A Pmat) (mat_trans A) i k) =
     Pmat i k + mat_mul D Pmat (mat_trans A) i k +
       mat_mul D A Pmat i k + Q1 i k - (mat_outer bbar bbar) i k) /\
    (let P_next :=
       mat_add (mat_mul D (mat_mul D A45 P45) (mat_trans A45)) Sigma45 in
     mat_trans P_next i45 k45 = P_next i45 k45) /\
    (let P1 := span_cov S32 N inv_N Phi M1 in
     let P2 := span_cov S32 N inv_N Phi M2 in
     let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 =
     sumN S32 (fun s1 =>
       sumN S32 (fun s2 =>
         sumN S32 (fun t1 =>
           sumN S32 (fun t2 =>
             K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))) /\
    (let cbar :=
       fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s =>
       p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
       p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) -
     cbar i34 * cbar k34 =
     sumN S_cnt (fun s =>
       p0 s * (W0 s i34 k34 +
         (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
       p1 s * (W1 s i34 k34 +
         (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) /\
    (let C_B := acc_prefix B37 h_step in
     (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
     c_start i37 * c_start j37 + c_start i37 * C_B j37 +
       C_B i37 * c_start j37 +
       sumN B37 (fun t =>
         acc_prefix t h_step i37 * h_step t j37 +
         h_step t i37 * acc_prefix t h_step j37 +
         h_step t i37 * h_step t j37)).
Proof.
  intros D B Pmat A Q1 bbar i k P45 A45 Sigma45 i45 k45
         S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34
         B37 c_start h_step i37 j37
         S32 N inv_N Phi M1 M2
         HB Hi Hk HPmat Hi45 Hk45 HP45 HSig45 Hsum.
  pose proof (eq30_macroscopic_noise_covariance_evolution_equivalence
                D B Pmat A Q1 bbar i k HB Hi Hk HPmat) as H30.
  destruct H30 as [H30a H30b].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact H30a.
  - exact H30b.
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D P45 A45 Sigma45 i45 k45 Hi45 Hk45 HP45 HSig45).
  - exact (eq32_highdim_frobenius_gram_isometry S32 N inv_N Phi M1 M2).
  - exact (eq34_two_phase_state_conditional_total_covariance
             S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34 Hsum).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B37 c_start h_step i37 j37).
Qed.
