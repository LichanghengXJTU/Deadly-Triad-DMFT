From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0146_step10_closed_macro_evolution_and_symmetry :
  forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i30 k30 : nat)
    (HB : (0 < B)%nat)
    (Hi30 : (i30 < D)%nat)
    (Hk30 : (k30 < D)%nat)
    (HP : forall (r s : nat), (r < D)%nat -> (s < D)%nat -> P r s = P s r)
    (D45 : nat) (P45 A_dyn Sigma_step : Mat) (i45 k45 : nat)
    (Hi45 : (i45 < D45)%nat)
    (Hk45 : (k45 < D45)%nat)
    (HP45 : forall (r s : nat), (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r)
    (HSig45 : forall (r s : nat), (r < D45)%nat -> (s < D45)%nat -> Sigma_step r s = Sigma_step s r)
    (S_gram N_gram : nat) (inv_N : R) (Phi M1 M2 : Mat)
    (S_cov : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
    (i34 k34 : nat)
    (Hsum : sumN S_cov (fun s => p0 s + p1 s) = 1)
    (B_acc : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
  (let B_r := INR B in
   let R_mat := mat_mul D P (mat_trans A) in
   let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
   let bbT := mat_outer bbar bbar in
   let I_p_A := mat_add mat_id A in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   P i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
     (1 / B_r) * (Q1 i30 k30 - bbT i30 k30) +
     ((B_r - 1) / B_r) * APA i30 k30 =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i30 k30 + D_eff i30 k30) /\
  (let B_r := INR B in
   let R_mat := mat_mul D P (mat_trans A) in
   let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
   let bbT := mat_outer bbar bbar in
   let I_p_A := mat_add mat_id A in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   B = 1%nat ->
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
   P i30 k30 + mat_mul D P (mat_trans A) i30 k30 +
     mat_mul D A P i30 k30 + Q1 i30 k30 - bbT i30 k30) /\
  (let P_next45 :=
     mat_add (mat_mul D45 (mat_mul D45 A_dyn P45) (mat_trans A_dyn)) Sigma_step
   in mat_trans P_next45 i45 k45 = P_next45 i45 k45) /\
  (let cbar := fun r => sumN S_cov (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
   sumN S_cov (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
     p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
   sumN S_cov (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
     p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) /\
  (let C_B := acc_prefix B_acc h_step in
   (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
   c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
   sumN B_acc (fun kk => acc_prefix kk h_step i37 * h_step kk j37 +
     h_step kk i37 * acc_prefix kk h_step j37 + h_step kk i37 * h_step kk j37)) /\
  (let P1 := span_cov S_gram N_gram inv_N Phi M1 in
   let P2 := span_cov S_gram N_gram inv_N Phi M2 in
   let K := gram_from_Phi N_gram inv_N Phi in
   frob_inner N_gram P1 P2 =
   sumN S_gram (fun s1 => sumN S_gram (fun s2 => sumN S_gram (fun t1 =>
     sumN S_gram (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))).
Proof.
  intros D B P A Q1 bbar i30 k30 HB Hi30 Hk30 HP
         D45 P45 A_dyn Sigma_step i45 k45 Hi45 Hk45 HP45 HSig45
         S_gram N_gram inv_N Phi M1 M2
         S_cov p0 p1 mu0 mu1 W0 W1 i34 k34 Hsum
         B_acc c_start h_step i37 j37.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (proj1
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A Q1 bbar i30 k30 HB Hi30 Hk30 HP)).
  - exact (proj2
      (eq30_macroscopic_noise_covariance_evolution_equivalence
         D B P A Q1 bbar i30 k30 HB Hi30 Hk30 HP)).
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry
      D45 P45 A_dyn Sigma_step i45 k45 Hi45 Hk45 HP45 HSig45).
  - exact (eq34_two_phase_state_conditional_total_covariance
      S_cov p0 p1 mu0 mu1 W0 W1 i34 k34 Hsum).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity
      B_acc c_start h_step i37 j37).
  - exact (eq32_highdim_frobenius_gram_isometry
      S_gram N_gram inv_N Phi M1 M2).
Qed.
