From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step10_eq30_concl (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat) : Prop :=
  let B_r := INR B in
  let R_mat := mat_mul D P (mat_trans A) in
  let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
  let bbT := mat_outer bbar bbar in
  let I_p_A := mat_add mat_id A in
  let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
  (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
  (B = 1%nat -> mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
   P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k).

Definition step10_eq45_concl (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat) : Prop :=
  let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
  mat_trans P_next i k = P_next i k.

Definition step10_eq34_concl (S_cnt : nat) (p0 p1 : Vec)
    (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i k : nat) : Prop :=
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
  sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
                        p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
  sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
                        p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))).

Definition step10_eq37_concl (B : nat) (c_start : Vec) (h_step : nat -> Vec) (i j : nat) : Prop :=
  let C_B := acc_prefix B h_step in
  (c_start i + C_B i) * (c_start j + C_B j) =
  c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
  sumN B (fun l => acc_prefix l h_step i * h_step l j +
                   h_step l i * acc_prefix l h_step j +
                   h_step l i * h_step l j).

Definition step10_eq32_concl (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat) : Prop :=
  let P1 := span_cov S_cnt N inv_N Phi M1 in
  let P2 := span_cov S_cnt N inv_N Phi M2 in
  let K := gram_from_Phi N inv_N Phi in
  frob_inner N P1 P2 =
  sumN S_cnt (fun s1 =>
    sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 =>
        sumN S_cnt (fun t2 =>
          K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))).

Theorem v0084_step10_closed_macro_evolution_and_symmetry :
  forall (D B S_cnt N : nat) (inv_N : R)
         (P A Q1 : Mat) (bbar : Vec)
         (A_dyn Sigma_step : Mat) (Phi M1 M2 : Mat)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (c_start : Vec) (h_step : nat -> Vec)
         (i k : nat)
         (HB : (0 < B)%nat) (Hi : (i < D)%nat) (Hk : (k < D)%nat)
         (HP : forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r)
         (HSigma : forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r)
         (Hsum : sumN S_cnt (fun s => p0 s + p1 s) = 1),
  (step10_eq30_concl D B P A Q1 bbar i k) /\
  ((step10_eq45_concl D P A_dyn Sigma_step i k) /\
  ((step10_eq34_concl S_cnt p0 p1 mu0 mu1 W0 W1 i k) /\
  ((step10_eq37_concl B c_start h_step i k) /\
   (step10_eq32_concl S_cnt N inv_N Phi M1 M2)))).
Proof.
  intros D B S_cnt N inv_N P A Q1 bbar A_dyn Sigma_step Phi M1 M2
         p0 p1 mu0 mu1 W0 W1 c_start h_step i k
         HB Hi Hk HP HSigma Hsum.
  split.
  { unfold step10_eq30_concl.
    exact (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k HB Hi Hk HP). }
  split.
  { unfold step10_eq45_concl.
    exact (eq45_closed_canonical_covariance_lyapunov_symmetry D P A_dyn Sigma_step i k Hi Hk HP HSigma). }
  split.
  { unfold step10_eq34_concl.
    exact (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k Hsum). }
  split.
  { unfold step10_eq37_concl.
    exact (eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k). }
  { unfold step10_eq32_concl.
    exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2). }
Qed.
