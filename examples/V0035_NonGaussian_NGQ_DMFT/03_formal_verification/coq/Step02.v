From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (N : nat) (w_next w_cur S_w : Vec) : R :=
  sumN N (fun j : nat => (w_next j - w_cur j - S_w j) ^ 2).

Theorem v0035_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (w_next w_cur S_w : Vec)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
    (forall j : nat, (j < N)%nat -> w_next j = w_cur j + S_w j) ->
    (let F_next := i_t + gamma * rho * F in
     let c_next_i := c_i + u_i + v_i * F in
     let c_next_j := c_j + u_j + v_j * F in
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
     (c_next_i * F_next =
        (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * (F ^ 2)) /\
     (c_next_i * c_next_j =
        (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * (F ^ 2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon))) /\
    step02_dirac_eval N w_next w_cur S_w = 0.
Proof.
  intros N w_next w_cur S_w i_t gamma rho F c_i c_j u_i u_j v_i v_j tau Hconstraint.
  split.
  - exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
             i_t gamma rho F c_i c_j u_i u_j v_i v_j tau).
  - unfold step02_dirac_eval.
    assert (Hext :
      sumN N (fun j : nat => (w_next j - w_cur j - S_w j) ^ 2) =
      sumN N (fun _ : nat => 0)).
    { apply sumN_ext.
      intros j Hj.
      specialize (Hconstraint j Hj).
      assert (H0 : w_next j - w_cur j - S_w j = 0) by lra.
      rewrite H0.
      ring. }
    rewrite Hext.
    apply sumN_zero.
Qed.
