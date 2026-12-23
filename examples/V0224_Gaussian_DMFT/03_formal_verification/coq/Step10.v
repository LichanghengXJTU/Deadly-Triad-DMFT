From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step10_R_mat (D : nat) (P A : Mat) : Mat :=
  mat_mul D P (mat_trans A).

Definition step10_APA (D : nat) (P A : Mat) : Mat :=
  mat_mul D (mat_mul D A P) (mat_trans A).

Definition step10_bbT (bbar : Vec) : Mat :=
  mat_outer bbar bbar.

Definition step10_I_p_A (A : Mat) : Mat :=
  mat_add mat_id A.

Definition step10_D_eff (B : nat) (D : nat) (P A Q1 : Mat) (bbar : Vec) : Mat :=
  fun r s => (1 / INR B) * (Q1 r s - step10_bbT bbar r s - step10_APA D P A r s).

Definition step10_eq30_first (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat) : Prop :=
  P i k + step10_R_mat D P A i k + step10_R_mat D P A k i +
  (1 / INR B) * (Q1 i k - step10_bbT bbar i k) +
  ((INR B - 1) / INR B) * step10_APA D P A i k =
  mat_mul D (mat_mul D (step10_I_p_A A) P) (mat_trans (step10_I_p_A A)) i k +
  step10_D_eff B D P A Q1 bbar i k.

Definition step10_eq30_second (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat) : Prop :=
  mat_mul D (mat_mul D (step10_I_p_A A) P) (mat_trans (step10_I_p_A A)) i k +
  step10_D_eff B D P A Q1 bbar i k =
  P i k + step10_R_mat D P A i k + mat_mul D A P i k + Q1 i k - step10_bbT bbar i k.

Definition step10_P_next (D : nat) (P A_dyn Sigma_step : Mat) : Mat :=
  mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step.

Definition step10_eq45 (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat) : Prop :=
  mat_trans (step10_P_next D P A_dyn Sigma_step) i k =
  step10_P_next D P A_dyn Sigma_step i k.

Definition step10_cbar (S : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) : Vec :=
  fun r => sumN S (fun s => p0 s * mu0 s r + p1 s * mu1 s r).

Definition step10_eq34 (S : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
  (W0 W1 : nat -> Mat) (i k : nat) : Prop :=
  sumN S (fun s =>
    p0 s * (W0 s i k + mu0 s i * mu0 s k) +
    p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
  step10_cbar S p0 p1 mu0 mu1 i * step10_cbar S p0 p1 mu0 mu1 k =
  sumN S (fun s =>
    p0 s * (W0 s i k + (mu0 s i - step10_cbar S p0 p1 mu0 mu1 i) *
                           (mu0 s k - step10_cbar S p0 p1 mu0 mu1 k)) +
    p1 s * (W1 s i k + (mu1 s i - step10_cbar S p0 p1 mu0 mu1 i) *
                         (mu1 s k - step10_cbar S p0 p1 mu0 mu1 k))).

Definition step10_eq37 (B : nat) (c_start : Vec) (h_step : nat -> Vec) (i j : nat) : Prop :=
  (c_start i + acc_prefix B h_step i) * (c_start j + acc_prefix B h_step j) =
  c_start i * c_start j + c_start i * acc_prefix B h_step j +
  acc_prefix B h_step i * c_start j +
  sumN B (fun k =>
    acc_prefix k h_step i * h_step k j +
    h_step k i * acc_prefix k h_step j +
    h_step k i * h_step k j).

Definition step10_span_cov (S_cnt N : nat) (inv_N : R) (Phi M : Mat) : Mat :=
  span_cov S_cnt N inv_N Phi M.

Definition step10_gram (N : nat) (inv_N : R) (Phi : Mat) : Mat :=
  gram_from_Phi N inv_N Phi.

Definition step10_eq32 (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat) : Prop :=
  frob_inner N (step10_span_cov S_cnt N inv_N Phi M1)
               (step10_span_cov S_cnt N inv_N Phi M2) =
  sumN S_cnt (fun s1 =>
    sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 =>
        sumN S_cnt (fun t2 =>
          step10_gram N inv_N Phi s1 t1 * M1 s1 s2 *
          step10_gram N inv_N Phi s2 t2 * M2 t1 t2)))).

Theorem v0224_step10_closed_macro_evolution_and_symmetry :
  forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
    (D45 : nat) (P45 A_dyn Sigma_step : Mat) (i45 k45 : nat)
    (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat)
    (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
    (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
  (0 < B)%nat ->
  (i < D)%nat ->
  (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  (i45 < D45)%nat ->
  (k45 < D45)%nat ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma_step r s = Sigma_step s r) ->
  sumN S34 (fun s => p0 s + p1 s) = 1 ->
  step10_eq30_first D B P A Q1 bbar i k /\
  (B = 1%nat -> step10_eq30_second D B P A Q1 bbar i k) /\
  step10_eq45 D45 P45 A_dyn Sigma_step i45 k45 /\
  step10_eq34 S34 p0 p1 mu0 mu1 W0 W1 i34 k34 /\
  step10_eq37 B37 c_start h_step i37 j37 /\
  step10_eq32 S_cnt N inv_N Phi M1 M2.
Proof.
  intros D B P A Q1 bbar i k D45 P45 A_dyn Sigma_step i45 k45
         S_cnt N inv_N Phi M1 M2 S34 p0 p1 mu0 mu1 W0 W1 i34 k34
         B37 c_start h_step i37 j37
         Hpos Hi Hk HP Hi45 Hk45 HP45 HSig45 Hsum34.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold step10_eq30_first, step10_R_mat, step10_APA, step10_bbT,
         step10_I_p_A, step10_D_eff.
    assert (H30 := eq30_macroscopic_noise_covariance_evolution_equivalence
                     D B P A Q1 bbar i k Hpos Hi Hk HP).
    destruct H30 as [H30a H30b].
    exact H30a.
  - intro HB1.
    unfold step10_eq30_second, step10_R_mat, step10_APA, step10_bbT,
         step10_I_p_A, step10_D_eff.
    assert (H30 := eq30_macroscopic_noise_covariance_evolution_equivalence
                     D B P A Q1 bbar i k Hpos Hi Hk HP).
    destruct H30 as [H30a H30b].
    exact (H30b HB1).
  - unfold step10_eq45, step10_P_next.
    exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D45 P45 A_dyn Sigma_step i45 k45 Hi45 Hk45 HP45 HSig45).
  - unfold step10_eq34, step10_cbar.
    exact (eq34_two_phase_state_conditional_total_covariance
             S34 p0 p1 mu0 mu1 W0 W1 i34 k34 Hsum34).
  - unfold step10_eq37.
    exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B37 c_start h_step i37 j37).
  - unfold step10_eq32, step10_span_cov, step10_gram.
    exact (eq32_highdim_frobenius_gram_isometry
             S_cnt N inv_N Phi M1 M2).
Qed.
