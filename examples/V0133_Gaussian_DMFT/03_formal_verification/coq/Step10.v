From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step10_eq30_prop (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat) : Prop :=
  let B_r := INR B in
  let R_mat := mat_mul D P (mat_trans A) in
  let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
  let bbT := mat_outer bbar bbar in
  let I_p_A := mat_add mat_id A in
  let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
  (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) +
    ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
  (B = 1%nat ->
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
   P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k).

Definition Step10_eq45_prop (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat) : Prop :=
  let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
  mat_trans P_next i k = P_next i k.

Definition Step10_eq34_prop (S_cnt : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
  (W0 W1 : nat -> Mat) (i k : nat) : Prop :=
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
  sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
                       p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
  sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
                       p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))).

Definition Step10_eq37_prop (B_bridge : nat) (c_start : Vec) (h_step : nat -> Vec) (i j : nat) : Prop :=
  let C_B := acc_prefix B_bridge h_step in
  (c_start i + C_B i) * (c_start j + C_B j) =
  c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
  sumN B_bridge (fun k0 => acc_prefix k0 h_step i * h_step k0 j +
                            h_step k0 i * acc_prefix k0 h_step j +
                            h_step k0 i * h_step k0 j).

Definition Step10_eq32_prop (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat) : Prop :=
  let P1 := span_cov S_cnt N inv_N Phi M1 in
  let P2 := span_cov S_cnt N inv_N Phi M2 in
  let K := gram_from_Phi N inv_N Phi in
  frob_inner N P1 P2 =
  sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
    K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))).

Theorem v0133_step10_closed_macro_evolution_and_symmetry :
  forall (D B S_cnt N : nat)
         (P A Q1 : Mat) (bbar : Vec)
         (A_dyn Sigma_step : Mat)
         (inv_N : R) (Phi M1 M2 : Mat)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (B_bridge : nat) (c_start : Vec) (h_step : nat -> Vec)
         (i k j : nat),
  (0 < B)%nat ->
  (i < D)%nat ->
  (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
  sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  (Step10_eq30_prop D B P A Q1 bbar i k /\
   (Step10_eq45_prop D P A_dyn Sigma_step i k /\
    (Step10_eq34_prop S_cnt p0 p1 mu0 mu1 W0 W1 i k /\
     (Step10_eq37_prop B_bridge c_start h_step i j /\
      Step10_eq32_prop S_cnt N inv_N Phi M1 M2)))).
Proof.
  intros D B S_cnt N P A Q1 bbar A_dyn Sigma_step inv_N Phi M1 M2
         p0 p1 mu0 mu1 W0 W1 B_bridge c_start h_step i k j
         H_B H_iD H_kD H_Psym H_Ssym H_p.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold Step10_eq30_prop.
    exact (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k H_B H_iD H_kD H_Psym).
  - unfold Step10_eq45_prop.
    exact (eq45_closed_canonical_covariance_lyapunov_symmetry D P A_dyn Sigma_step i k H_iD H_kD H_Psym H_Ssym).
  - unfold Step10_eq34_prop.
    exact (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k H_p).
  - unfold Step10_eq37_prop.
    exact (eq37_markov_intra_batch_forward_backward_bridge_identity B_bridge c_start h_step i j).
  - unfold Step10_eq32_prop.
    exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2).
Qed.
