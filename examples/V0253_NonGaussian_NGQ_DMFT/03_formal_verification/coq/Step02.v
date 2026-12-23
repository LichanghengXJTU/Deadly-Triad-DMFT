From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0253_ngq_step02_dirac_and_kesten_step :
  forall (v : Vec) (phi : Vec -> R)
         (i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau : R),
    (dirac_eval v phi = phi v) /\
    (let F_next := i_t + gamma * rho * Fcur in
     let c_next_i := c_i + u_i + v_i * Fcur in
     let c_next_j := c_j + u_j + v_j * Fcur in
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * Fcur + (gamma ^ 2) * (rho ^ 2) * (Fcur ^ 2)) /\
     (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * Fcur + (v_i * gamma * rho) * (Fcur ^ 2)) /\
     (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * Fcur + (v_i * v_j) * (Fcur ^ 2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon))).
Proof.
  intros v phi i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau.
  split.
  - unfold dirac_eval; reflexivity.
  - exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
             i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau).
Qed.
