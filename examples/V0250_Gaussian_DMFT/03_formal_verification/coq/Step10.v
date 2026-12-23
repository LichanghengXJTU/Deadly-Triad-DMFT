From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0250_step10_closed_macro_evolution_and_symmetry :
  forall (D B S_cnt N : nat)
         (P A Q1 : Mat)
         (bbar : Vec)
         (A45 Sigma45 : Mat)
         (i30 k30 i45 k45 : nat)
         (inv_N : R)
         (Phi M1 M2 : Mat)
         (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (i34 k34 : nat)
         (B37 : nat)
         (c_start : Vec)
         (h_step : nat -> Vec)
         (i37 j37 : nat),
         (0 < B)%nat ->
         (i30 < D)%nat ->
         (k30 < D)%nat ->
         (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
         (i45 < D)%nat ->
         (k45 < D)%nat ->
         (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma45 r s = Sigma45 s r) ->
         sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    ((let B_r := INR B in
      let R_mat := mat_mul D P (mat_trans A) in
      let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
      let bbT := mat_outer bbar bbar in
      let I_p_A := mat_add mat_id A in
      let D_eff := fun r s => 1 / B_r * (Q1 r s - bbT r s - APA r s) in
      P i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
        1 / B_r * (Q1 i30 k30 - bbT i30 k30) + (B_r - 1) / B_r * APA i30 k30 =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i30 k30 + D_eff i30 k30
      /\ (B = 1%nat ->
           mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
           P i30 k30 + mat_mul D P (mat_trans A) i30 k30 + mat_mul D A P i30 k30 + Q1 i30 k30 - bbT i30 k30)
     )
     /\
     (let P_next := mat_add (mat_mul D (mat_mul D A45 P) (mat_trans A45)) Sigma45 in
      mat_trans P_next i45 k45 = P_next i45 k45)
     /\
     (let P32_1 := span_cov S_cnt N inv_N Phi M1 in
      let P32_2 := span_cov S_cnt N inv_N Phi M2 in
      let K := gram_from_Phi N inv_N Phi in
      frob_inner N P32_1 P32_2 =
      sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))
     /\
     (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
      sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) + p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
      sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) + p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34))))
     /\
     (let C_B := acc_prefix B37 h_step in
      (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
      c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
      sumN B37 (fun k => acc_prefix k h_step i37 * h_step k j37 + h_step k i37 * acc_prefix k h_step j37 + h_step k i37 * h_step k j37))
    ).
Proof.
  intros D B S_cnt N P A Q1 bbar A45 Sigma45 i30 k30 i45 k45 inv_N Phi M1 M2
         p0 p1 mu0 mu1 W0 W1 i34 k34 B37 c_start h_step i37 j37
         Hpos Hi30 Hk30 HP Hi45 Hk45 HSigma Hsum.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i30 k30 Hpos Hi30 Hk30 HP).
  - exact (eq45_closed_canonical_covariance_lyapunov_symmetry D P A45 Sigma45 i45 k45 Hi45 Hk45 HP HSigma).
  - exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2).
  - exact (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34 Hsum).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity B37 c_start h_step i37 j37).
Qed.
