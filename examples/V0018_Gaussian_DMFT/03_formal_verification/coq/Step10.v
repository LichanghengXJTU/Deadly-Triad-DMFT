From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0018_step10_closed_macro_evolution_and_symmetry :
  forall
    (D B30 : nat) (P30 A30 Q1 : Mat) (bbar30 : Vec) (i30 k30 : nat)
    (H30_B : (0 < B30)%nat)
    (H30_i : (i30 < D)%nat)
    (H30_k : (k30 < D)%nat)
    (H30_sym : forall r s,
       (r < D)%nat -> (s < D)%nat -> P30 r s = P30 s r)
    (P45 A45 Sigma45 : Mat) (i45 k45 : nat)
    (H45_i : (i45 < D)%nat)
    (H45_k : (k45 < D)%nat)
    (H45_symP : forall r s,
       (r < D)%nat -> (s < D)%nat -> P45 r s = P45 s r)
    (H45_symS : forall r s,
       (r < D)%nat -> (s < D)%nat -> Sigma45 r s = Sigma45 s r)
    (S_cnt N : nat) (inv_N : R) (PhiSpan M1 M2 : Mat)
    (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
    (i34 k34 : nat)
    (H34_norm : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
  (let B_r := INR B30 in
   let R_mat := mat_mul D P30 (mat_trans A30) in
   let APA := mat_mul D (mat_mul D A30 P30) (mat_trans A30) in
   let bbT := mat_outer bbar30 bbar30 in
   let I_p_A := mat_add mat_id A30 in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
     (1 / B_r) * (Q1 i30 k30 - bbT i30 k30) +
     ((B_r - 1) / B_r) * APA i30 k30 =
     mat_mul D (mat_mul D I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30)
  /\
  (let B_r := INR B30 in
   let R_mat := mat_mul D P30 (mat_trans A30) in
   let APA := mat_mul D (mat_mul D A30 P30) (mat_trans A30) in
   let bbT := mat_outer bbar30 bbar30 in
   let I_p_A := mat_add mat_id A30 in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   B30 = 1%nat ->
     mat_mul D (mat_mul D I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
     P30 i30 k30 + mat_mul D P30 (mat_trans A30) i30 k30 +
     mat_mul D A30 P30 i30 k30 + Q1 i30 k30 - bbT i30 k30)
  /\
  (let P_next :=
     mat_add (mat_mul D (mat_mul D A45 P45) (mat_trans A45)) Sigma45 in
   mat_trans P_next i45 k45 = P_next i45 k45)
  /\
  (let P1 := span_cov S_cnt N inv_N PhiSpan M1 in
   let P2 := span_cov S_cnt N inv_N PhiSpan M2 in
   let K := gram_from_Phi N inv_N PhiSpan in
   frob_inner N P1 P2 =
     sumN S_cnt
       (fun s1 =>
          sumN S_cnt
            (fun s2 =>
               sumN S_cnt
                 (fun t1 =>
                    sumN S_cnt
                      (fun t2 =>
                         K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))
  /\
  (let cbar :=
     fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
   sumN S_cnt
        (fun s =>
           p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
           p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) -
     cbar i34 * cbar k34 =
   sumN S_cnt
        (fun s =>
           p0 s *
             (W0 s i34 k34 +
              (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
           p1 s *
             (W1 s i34 k34 +
              (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34))))
  /\
  (let C_B := acc_prefix B37 h_step in
   (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
     c_start i37 * c_start j37 + c_start i37 * C_B j37 +
     C_B i37 * c_start j37 +
     sumN B37
       (fun k =>
          acc_prefix k h_step i37 * h_step k j37 +
          h_step k i37 * acc_prefix k h_step j37 +
          h_step k i37 * h_step k j37)).
Proof.
  intros D B30 P30 A30 Q1 bbar30 i30 k30 H30_B H30_i H30_k H30_sym
         P45 A45 Sigma45 i45 k45 H45_i H45_k H45_symP H45_symS
         S_cnt N inv_N PhiSpan M1 M2
         p0 p1 mu0 mu1 W0 W1 i34 k34 H34_norm
         B37 c_start h_step i37 j37.
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1
             (eq30_macroscopic_noise_covariance_evolution_equivalence
                D B30 P30 A30 Q1 bbar30 i30 k30
                H30_B H30_i H30_k H30_sym)).
  - exact (proj2
             (eq30_macroscopic_noise_covariance_evolution_equivalence
                D B30 P30 A30 Q1 bbar30 i30 k30
                H30_B H30_i H30_k H30_sym)).
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry
             D P45 A45 Sigma45 i45 k45
             H45_i H45_k H45_symP H45_symS).
  - exact (eq32_highdim_frobenius_gram_isometry
             S_cnt N inv_N PhiSpan M1 M2).
  - exact (eq34_two_phase_state_conditional_total_covariance
             S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34 H34_norm).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity
             B37 c_start h_step i37 j37).
Qed.
