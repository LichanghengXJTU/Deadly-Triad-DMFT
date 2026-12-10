From Coq Require Import Reals Lra.
From V0030Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Check v0030_ngq_step01_markov_trace_fgf.
Check v0030_ngq_step02_dirac_and_kesten_step.
Check v0030_ngq_step03_fourier_trace_split.
Check v0030_ngq_step04_trace_36_term_expansion.
Check v0030_ngq_step05_trace_Q_parameters.
Check v0030_ngq_step06_weighted_macro_split.
Check v0030_ngq_step07_kernel_span_projection.
Check v0030_ngq_step08_functional_measure_pushforward.
Check v0030_ngq_step09_compact_measure_pole_elimination.
Check v0030_ngq_step10_frechet_covariance_evolution.
Check v0030_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0030_complete_dmft_derivation_certified :
  forall (Omega : Type) (E : NormExpectation Omega)
         (L N M D B S_cnt : nat) (X_traj : Omega -> nat -> Param3)
         (P A Q1 : Mat) (bbar p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (c_start : Vec) (h_step : nat -> Vec) (Phi M1 M2 : Mat) (inv_N : R) (i k : nat),
    (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    let B_r   := INR B in
    let R_mat := mat_mul D P (mat_trans A) in
    let APA   := mat_mul D (mat_mul D A P) (mat_trans A) in
    let bbT   := mat_outer bbar bbar in
    let I_p_A := mat_add mat_id A in
    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
    let cbar  := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
    let C_B   := acc_prefix B h_step in
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
    (sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) /\
    ((c_start i + C_B i) * (c_start k + C_B k) =
     c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
     sumN B (fun b => acc_prefix b h_step i * h_step b k + h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) /\
    (frob_inner N (span_cov S_cnt N inv_N Phi M1) (span_cov S_cnt N inv_N Phi M2) =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
       gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 * gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2))))).
Proof.
  intros Omega E L N M D B S_cnt X_traj P A Q1 bbar p0 p1 mu0 mu1 W0 W1 c_start h_step Phi M1 M2 inv_N i k HB Hi Hk HsymP Hmass.
  destruct (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k HB Hi Hk HsymP) as [Heq30 _].
  repeat split.
  - exact (eq05_fgf_zero_source_normalization E L N M X_traj).
  - exact Heq30.
  - exact (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k Hmass).
  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k).
  - exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2).
Qed.
