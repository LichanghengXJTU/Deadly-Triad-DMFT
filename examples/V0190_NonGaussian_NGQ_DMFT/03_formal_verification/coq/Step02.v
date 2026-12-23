From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step02_dot_scale_r :
  forall (N : nat) (u v : Vec) (c : R),
    dot N u (fun j => c * v j) = c * dot N u v.
Proof.
  intros N u v c.
  unfold dot.
  rewrite <- (sumN_scale_l N c (fun j => u j * v j)).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Theorem v0190_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (p : Param3) (v : Vec) (c : R)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau xS sigpi Delta Ract : R),
    sigpi <> 0 ->
    (dot N (p_w p) (fun j => c * v j) +
     dot N (p_pi p) (fun j => c * v j) +
     dot N (p_mu p) (fun j => c * v j) =
     c * (dot N (p_w p) v + dot N (p_pi p) v + dot N (p_mu p) v)) /\
    (F * rho * Delta = F * (rho * Delta)) /\
    ((1 + xS / 2) * rho * Delta * Ract * (1 / sigpi ^ 2) =
     (1 + xS / 2) * (rho * Delta * Ract / sigpi ^ 2)) /\
    (let F_next := i_t + gamma * rho * F in
     let c_next_i := c_i + u_i + v_i * F in
     let c_next_j := c_j + u_j + v_j * F in
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
     (c_next_i * F_next =
      (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * (F ^ 2)) /\
     (c_next_i * c_next_j =
      (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * (F ^ 2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon))).
Proof.
  intros N p v c i_t gamma rho F c_i c_j u_i u_j v_i v_j tau xS sigpi Delta Ract Hsig.
  split.
  - rewrite Step02_dot_scale_r.
    rewrite Step02_dot_scale_r.
    rewrite Step02_dot_scale_r.
    ring.
  - split.
    + ring.
    + split.
      * assert (Hsig2 : sigpi ^ 2 <> 0) by (intro H; apply Hsig; nra).
        field; repeat split; try assumption; try lra; try nra.
      * exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                 i_t gamma rho F c_i c_j u_i u_j v_i v_j tau).
Qed.
