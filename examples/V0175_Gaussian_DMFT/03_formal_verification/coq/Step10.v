From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0175_step10_closed_macro_evolution_and_symmetry :
  forall (D : nat) (Bbatch : nat) (Pmat Amat Q1mat : Mat) (bbar : Vec) (i k : nat)
         (P_lyap A_dyn Sigma_step : Mat)
         (S_cnt Ndim : nat) (invN : R) (Phi M1 M2 : Mat)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (Bbridge : nat) (c_start : Vec) (h_step : nat -> Vec) (j : nat),
    (0 < Bbatch)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Pmat r s = Pmat s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P_lyap r s = P_lyap s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (let B_r := INR Bbatch in
     let R_mat := mat_mul D Pmat (mat_trans Amat) in
     let APA := mat_mul D (mat_mul D Amat Pmat) (mat_trans Amat) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id Amat in
     let D_eff := fun r s => (1 / B_r) * (Q1mat r s - bbT r s - APA r s) in
     (Pmat i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1mat i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A Pmat) (mat_trans I_p_A) i k + D_eff i k) /\
     (Bbatch = 1%nat ->
      mat_mul D (mat_mul D I_p_A Pmat) (mat_trans I_p_A) i k + D_eff i k =
      Pmat i k + mat_mul D Pmat (mat_trans Amat) i k + mat_mul D Amat Pmat i k + Q1mat i k - bbT i k)) /\
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P_lyap) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i k = P_next i k) /\
    (let P1 := span_cov S_cnt Ndim invN Phi M1 in
     let P2 := span_cov S_cnt Ndim invN Phi M2 in
     let K := gram_from_Phi Ndim invN Phi in
     frob_inner Ndim P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
       K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))) /\
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) /\
    (let C_B := acc_prefix Bbridge h_step in
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN Bbridge (fun q => acc_prefix q h_step i * h_step q j + h_step q i * acc_prefix q h_step j + h_step q i * h_step q j)).
Proof.
  intros D Bbatch Pmat Amat Q1mat bbar i k P_lyap A_dyn Sigma_step
         S_cnt Ndim invN Phi M1 M2 p0 p1 mu0 mu1 W0 W1 Bbridge c_start h_step j
         HBpos HiD HkD HP_sym HPlyap HS_sym Hp_sum.
  pose proof (eq30_macroscopic_noise_covariance_evolution_equivalence
                D Bbatch Pmat Amat Q1mat bbar i k HBpos HiD HkD HP_sym) as H30.
  pose proof (eq45_closed_canonical_covariance_lyapunov_symmetry
                D P_lyap A_dyn Sigma_step i k HiD HkD HPlyap HS_sym) as H45.
  pose proof (eq32_highdim_frobenius_gram_isometry
                S_cnt Ndim invN Phi M1 M2) as H32.
  pose proof (eq34_two_phase_state_conditional_total_covariance
                S_cnt p0 p1 mu0 mu1 W0 W1 i k Hp_sum) as H34.
  pose proof (eq37_markov_intra_batch_forward_backward_bridge_identity
                Bbridge c_start h_step i j) as H37.
  split.
  - exact H30.
  - split.
    + exact H45.
    + split.
      * exact H32.
      * split.
        -- exact H34.
        -- exact H37.
Qed.
