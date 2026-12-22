From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0032_ngq_step02_dirac_and_kesten_step
  (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R)
  (Dn : nat) (phi : Vec) (G : nat -> R -> R) :
  (dirac_eval Dn (fun y1 : nat => dirac_eval (phi y1) (fun y2 : R => G y1 y2)) = G Dn (phi Dn)) /\
  ((i_t + gamma * rho * F)^2 =
    i_t^2 + 2 * gamma * i_t * rho * F + (gamma^2) * (rho^2) * (F^2)) /\
  ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
    (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * (F^2)) /\
  ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
    (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * (F^2)) /\
  (let g_canon := 199 / 200 in
   let sp_canon := 4 / 5 in
   let h_canon := 34 / 25 in
   let base_l2 := (g_canon^2) / (sp_canon * sqrt h_canon) in
   1 < base_l2 /\ 1 < base_l2 * exp ((tau^2) / h_canon)).
Proof.
  split.
  - exact (eq06_dirac_embedding_elimination Dn phi G).
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) as H39.
    cbn zeta in H39.
    cbn zeta.
    exact H39.
Qed.
