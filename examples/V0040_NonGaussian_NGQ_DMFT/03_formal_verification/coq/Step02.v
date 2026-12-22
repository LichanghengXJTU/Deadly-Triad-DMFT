From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step02_dirac_eval :
  forall (N B : nat) (w psi : Vec) (Fw : nat -> Vec) (c : R),
    dot N (fun j => w j + c * sumN B (fun b => Fw b j)) psi
    = dot N w psi + c * sumN B (fun b => dot N (Fw b) psi).
Proof.
  intros N B w psi Fw c.
  unfold dot.
  rewrite (sumN_comm B N (fun b j => Fw b j * psi j)).
  rewrite <- (sumN_scale_l N c (fun j => sumN B (fun b => Fw b j * psi j))).
  rewrite <- (sumN_plus N (fun j => w j * psi j)
                    (fun j => c * sumN B (fun b => Fw b j * psi j))).
  apply sumN_ext.
  intros j Hj.
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0040_ngq_step02_dirac_and_kesten_step :
  forall (N B : nat) (w psi : Vec) (Fw : nat -> Vec) (c : R)
         (i_t gamma rho F_cur c_i c_j u_i u_j v_i v_j tau : R),
    (dot N (fun j => w j + c * sumN B (fun b => Fw b j)) psi
      = dot N w psi + c * sumN B (fun b => dot N (Fw b) psi))
    /\
    (let F_next := i_t + gamma * rho * F_cur in
     let c_next_i := c_i + u_i + v_i * F_cur in
     let c_next_j := c_j + u_j + v_j * F_cur in
     (F_next^2 = i_t^2 + 2 * gamma * i_t * rho * F_cur + (gamma^2) * (rho^2) * (F_cur^2)) /\
     (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F_cur + (v_i * gamma * rho) * (F_cur^2)) /\
     (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F_cur + (v_i * v_j) * (F_cur^2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon^2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau^2) / h_canon))).
Proof.
  intros N B w psi Fw c i_t gamma rho F_cur c_i c_j u_i u_j v_i v_j tau.
  split.
  - apply step02_dirac_eval.
  - exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
             i_t gamma rho F_cur c_i c_j u_i u_j v_i v_j tau).
Qed.
