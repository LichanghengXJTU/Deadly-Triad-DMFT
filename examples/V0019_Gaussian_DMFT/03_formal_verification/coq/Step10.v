From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step10_prop_of {P : Prop} (_ : P) : Prop := P.

Theorem v0019_step10_closed_macro_evolution_and_symmetry :
  (forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
      (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->
      (forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
      let B_r := INR B in
      let R_mat := mat_mul D P (mat_trans A) in
      let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
      let bbT := mat_outer bbar bbar in
      let I_p_A := mat_add mat_id A in
      let D_eff := fun r s : nat => 1 / B_r * (Q1 r s - bbT r s - APA r s) in
      P i k + R_mat i k + mat_trans R_mat i k +
      1 / B_r * (Q1 i k - bbT i k) + (B_r - 1) / B_r * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k /\
      (B = 1%nat ->
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
       P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k +
       Q1 i k - bbT i k))
  /\
  (forall (D : nat) (P A Sigma : Mat) (i k : nat),
      (i < D)%nat -> (k < D)%nat ->
      (forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
      (forall r s : nat, (r < D)%nat -> (s < D)%nat -> Sigma r s = Sigma s r) ->
      let P_next := mat_add (mat_mul D (mat_mul D A P) (mat_trans A)) Sigma in
      mat_trans P_next i k = P_next i k)
  /\
  step10_prop_of eq34_two_phase_state_conditional_total_covariance /\
  step10_prop_of eq37_markov_intra_batch_forward_backward_bridge_identity /\
  step10_prop_of eq32_highdim_frobenius_gram_isometry.
Proof.
  split; [
    intros D B P A Q1 bbar i k HB Hi Hk HP;
    change (
      let B_r := INR B in
      let R_mat := mat_mul D P (mat_trans A) in
      let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
      let bbT := mat_outer bbar bbar in
      let I_p_A := mat_add mat_id A in
      let D_eff := fun r s : nat => 1 / B_r * (Q1 r s - bbT r s - APA r s) in
      P i k + R_mat i k + mat_trans R_mat i k +
      1 / B_r * (Q1 i k - bbT i k) + (B_r - 1) / B_r * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k /\
      (B = 1%nat ->
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
       P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k +
       Q1 i k - bbT i k)
    );
    exact (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k HB Hi Hk HP)
  | split; [
      intros D P A Sigma i k Hi Hk HP HS;
      change (
        let P_next := mat_add (mat_mul D (mat_mul D A P) (mat_trans A)) Sigma in
        mat_trans P_next i k = P_next i k
      );
      exact (eq45_closed_canonical_covariance_lyapunov_symmetry D P A Sigma i k Hi Hk HP HS)
    | split; [
        unfold step10_prop_of; exact eq34_two_phase_state_conditional_total_covariance
      | split; [
          unfold step10_prop_of; exact eq37_markov_intra_batch_forward_backward_bridge_identity
        | unfold step10_prop_of; exact eq32_highdim_frobenius_gram_isometry
        ]
      ]
    ]
  ].
Qed.
