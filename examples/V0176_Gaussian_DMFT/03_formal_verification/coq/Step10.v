From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0176_step10_closed_macro_evolution_and_symmetry :
  forall
    (D30 B30 : nat) (P30 A30 Q1_30 : Mat)
    (bbar30 : Vec) (i30 k30 : nat),
    (0 < B30)%nat ->
    (i30 < D30)%nat ->
    (k30 < D30)%nat ->
    (forall r s, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
  forall
    (D45 : nat) (P45 Adyn45 Sigma45 : Mat) (i45 k45 : nat),
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
  forall
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M1_32 M2_32 : Mat),
  forall
    (S34 : nat) (p0_34 p1_34 : Vec)
    (mu0_34 mu1_34 : nat -> Vec)
    (W0_34 W1_34 : nat -> Mat) (i34 k34 : nat),
    sumN S34 (fun s => p0_34 s + p1_34 s) = 1 ->
  forall
    (B37 : nat) (cstart37 : Vec) (hstep37 : nat -> Vec)
    (i37 j37 : nat),
    (let B_r := INR B30 in
     let R_mat := mat_mul D30 P30 (mat_trans A30) in
     let APA := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) in
     let bbT := mat_outer bbar30 bbar30 in
     let I_p_A := mat_add mat_id A30 in
     let D_eff := fun r s =>
       (1 / B_r) * (Q1_30 r s - bbT r s - APA r s) in
     (P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
        (1 / B_r) * (Q1_30 i30 k30 - bbT i30 k30) +
        ((B_r - 1) / B_r) * APA i30 k30 =
      mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 +
        D_eff i30 k30) /\
     (B30 = 1%nat ->
      mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 +
        D_eff i30 k30 =
      P30 i30 k30 + mat_mul D30 P30 (mat_trans A30) i30 k30 +
        mat_mul D30 A30 P30 i30 k30 + Q1_30 i30 k30 -
        bbT i30 k30)) /\
    (let P_next := mat_add
        (mat_mul D45 (mat_mul D45 Adyn45 P45) (mat_trans Adyn45))
        Sigma45 in
     mat_trans P_next i45 k45 = P_next i45 k45) /\
    (let P1 := span_cov S32 N32 inv_N32 Phi32 M1_32 in
     let P2 := span_cov S32 N32 inv_N32 Phi32 M2_32 in
     let K := gram_from_Phi N32 inv_N32 Phi32 in
     frob_inner N32 P1 P2 =
       sumN S32 (fun s1 =>
         sumN S32 (fun s2 =>
           sumN S32 (fun t1 =>
             sumN S32 (fun t2 =>
               K s1 t1 * M1_32 s1 s2 * K s2 t2 * M2_32 t1 t2))))) /\
    (let cbar := fun r =>
       sumN S34 (fun s =>
         p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r) in
     sumN S34 (fun s =>
       p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) +
       p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) -
       cbar i34 * cbar k34 =
     sumN S34 (fun s =>
       p0_34 s * (W0_34 s i34 k34 +
         (mu0_34 s i34 - cbar i34) * (mu0_34 s k34 - cbar k34)) +
       p1_34 s * (W1_34 s i34 k34 +
         (mu1_34 s i34 - cbar i34) * (mu1_34 s k34 - cbar k34)))) /\
    (let C_B := acc_prefix B37 hstep37 in
     (cstart37 i37 + C_B i37) * (cstart37 j37 + C_B j37) =
       cstart37 i37 * cstart37 j37 +
       cstart37 i37 * C_B j37 +
       C_B i37 * cstart37 j37 +
       sumN B37 (fun k =>
         acc_prefix k hstep37 i37 * hstep37 k j37 +
         hstep37 k i37 * acc_prefix k hstep37 j37 +
         hstep37 k i37 * hstep37 k j37)).
Proof.
  intros D30 B30 P30 A30 Q1_30 bbar30 i30 k30 Hpos30 Hi30 Hk30 HPsym30
         D45 P45 Adyn45 Sigma45 i45 k45 Hi45 Hk45 HPsym45 HSigsym45
         S32 N32 inv_N32 Phi32 M1_32 M2_32
         S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34 Hsum34
         B37 cstart37 hstep37 i37 j37.
  assert (H30 := eq30_macroscopic_noise_covariance_evolution_equivalence
         D30 B30 P30 A30 Q1_30 bbar30 i30 k30 Hpos30 Hi30 Hk30 HPsym30).
  destruct H30 as [H30a H30b].
  assert (H45 := eq45_closed_canonical_covariance_lyapunov_symmetry
         D45 P45 Adyn45 Sigma45 i45 k45 Hi45 Hk45 HPsym45 HSigsym45).
  assert (H32 := eq32_highdim_frobenius_gram_isometry
         S32 N32 inv_N32 Phi32 M1_32 M2_32).
  assert (H34 := eq34_two_phase_state_conditional_total_covariance
         S34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34 Hsum34).
  assert (H37 := eq37_markov_intra_batch_forward_backward_bridge_identity
         B37 cstart37 hstep37 i37 j37).
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - exact H30a.
  - exact H30b.
  - exact H45.
  - exact H32.
  - exact H34.
  - exact H37.
Qed.
