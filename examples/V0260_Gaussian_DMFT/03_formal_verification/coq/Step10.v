From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0260_step10_closed_macro_evolution_and_symmetry :
  forall (d30 b30 : nat) (p30 a30 q30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
         (d45 : nat) (p45 a45 sig45 : Mat) (i45 k45 : nat)
         (s34 : nat) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : nat -> Vec)
         (w0_34 w1_34 : nat -> Mat) (i34 k34 : nat)
         (b37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat)
         (s32 n32 : nat) (inv_n32 : R) (phi32 m1_32 m2_32 : Mat),
  (0 < b30)%nat ->
  (i30 < d30)%nat ->
  (k30 < d30)%nat ->
  (forall r s, (r < d30)%nat -> (s < d30)%nat -> p30 r s = p30 s r) ->
  (i45 < d45)%nat ->
  (k45 < d45)%nat ->
  (forall r s, (r < d45)%nat -> (s < d45)%nat -> p45 r s = p45 s r) ->
  (forall r s, (r < d45)%nat -> (s < d45)%nat -> sig45 r s = sig45 s r) ->
  sumN s34 (fun s => p0_34 s + p1_34 s) = 1 ->
  (let b_r := INR b30 in
   let r_mat := mat_mul d30 p30 (mat_trans a30) in
   let apa := mat_mul d30 (mat_mul d30 a30 p30) (mat_trans a30) in
   let bbt := mat_outer bbar30 bbar30 in
   let i_p_a := mat_add mat_id a30 in
   let d_eff := fun r s => (1 / b_r) * (q30 r s - bbt r s - apa r s) in
   (p30 i30 k30 + r_mat i30 k30 + mat_trans r_mat i30 k30 +
      (1 / b_r) * (q30 i30 k30 - bbt i30 k30) +
      ((b_r - 1) / b_r) * apa i30 k30 =
    mat_mul d30 (mat_mul d30 i_p_a p30) (mat_trans i_p_a) i30 k30 +
      d_eff i30 k30)
   /\
   (b30 = 1%nat ->
    mat_mul d30 (mat_mul d30 i_p_a p30) (mat_trans i_p_a) i30 k30 +
      d_eff i30 k30 =
    p30 i30 k30 + mat_mul d30 p30 (mat_trans a30) i30 k30 +
      mat_mul d30 a30 p30 i30 k30 + q30 i30 k30 - bbt i30 k30))
  /\
  (
   (let p_next :=
      mat_add (mat_mul d45 (mat_mul d45 a45 p45) (mat_trans a45)) sig45 in
    mat_trans p_next i45 k45 = p_next i45 k45)
   /\
   (
    (let cbar :=
       fun r => sumN s34 (fun s => p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r) in
     sumN s34 (fun s =>
       p0_34 s * (w0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) +
       p1_34 s * (w1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) -
       cbar i34 * cbar k34 =
     sumN s34 (fun s =>
       p0_34 s * (w0_34 s i34 k34 +
         (mu0_34 s i34 - cbar i34) * (mu0_34 s k34 - cbar k34)) +
       p1_34 s * (w1_34 s i34 k34 +
         (mu1_34 s i34 - cbar i34) * (mu1_34 s k34 - cbar k34))))
    /\
    (
     (let c_acc := acc_prefix b37 h_step37 in
      (c_start37 i37 + c_acc i37) * (c_start37 j37 + c_acc j37) =
      c_start37 i37 * c_start37 j37 + c_start37 i37 * c_acc j37 +
        c_acc i37 * c_start37 j37 +
        sumN b37 (fun k =>
          acc_prefix k h_step37 i37 * h_step37 k j37 +
          h_step37 k i37 * acc_prefix k h_step37 j37 +
          h_step37 k i37 * h_step37 k j37))
     /\
     (let p1_span := span_cov s32 n32 inv_n32 phi32 m1_32 in
      let p2_span := span_cov s32 n32 inv_n32 phi32 m2_32 in
      let k_gram := gram_from_Phi n32 inv_n32 phi32 in
      frob_inner n32 p1_span p2_span =
      sumN s32 (fun s1 =>
        sumN s32 (fun s2 =>
          sumN s32 (fun t1 =>
            sumN s32 (fun t2 =>
              k_gram s1 t1 * m1_32 s1 s2 * k_gram s2 t2 * m2_32 t1 t2)
          )
        )
      )
     )
    )
   )
  )
.
Proof.
  intros d30 b30 p30 a30 q30 bbar30 i30 k30
         d45 p45 a45 sig45 i45 k45
         s34 p0_34 p1_34 mu0_34 mu1_34 w0_34 w1_34 i34 k34
         b37 c_start37 h_step37 i37 j37
         s32 n32 inv_n32 phi32 m1_32 m2_32
         H30pos H30i H30k H30sym
         H45i H45k H45symP H45symS
         H34sum.
  split.
  - exact (eq30_macroscopic_noise_covariance_evolution_equivalence
             d30 b30 p30 a30 q30 bbar30 i30 k30
             H30pos H30i H30k H30sym).
  - split.
    + exact (eq45_closed_canonical_covariance_lyapunov_symmetry
               d45 p45 a45 sig45 i45 k45
               H45i H45k H45symP H45symS).
    + split.
      * exact (eq34_two_phase_state_conditional_total_covariance
                 s34 p0_34 p1_34 mu0_34 mu1_34 w0_34 w1_34 i34 k34 H34sum).
      * split.
        -- exact (eq37_markov_intra_batch_forward_backward_bridge_identity
                    b37 c_start37 h_step37 i37 j37).
        -- exact (eq32_highdim_frobenius_gram_isometry
                    s32 n32 inv_n32 phi32 m1_32 m2_32).
Qed.
