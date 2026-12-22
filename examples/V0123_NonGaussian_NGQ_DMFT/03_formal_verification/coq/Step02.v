From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_kesten_goal
  (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R) : Prop :=
  let F_next := i_t + gamma * rho * F in
  let c_next_i := c_i + u_i + v_i * F in
  let c_next_j := c_j + u_j + v_j * F in
  (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
  (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * (F ^ 2)) /\
  (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * (F ^ 2)) /\
  (let g_canon := 199 / 200 in
   let sp_canon := 4 / 5 in
   let h_canon := 34 / 25 in
   let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
   1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon)).

Theorem v0123_ngq_step02_dirac_and_kesten_step :
  forall (G : R -> R -> R) (t1 : R) (t2 : R -> R)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
    dirac_eval G (fun H => H t1 (t2 t1)) = G t1 (t2 t1) /\
    Step02_kesten_goal i_t gamma rho F c_i c_j u_i u_j v_i v_j tau.
Proof.
  intros G t1 t2 i_t gamma rho F c_i c_j u_i u_j v_i v_j tau.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - reflexivity.
  - unfold Step02_kesten_goal.
    exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
             i_t gamma rho F c_i c_j u_i u_j v_i v_j tau).
Qed.
