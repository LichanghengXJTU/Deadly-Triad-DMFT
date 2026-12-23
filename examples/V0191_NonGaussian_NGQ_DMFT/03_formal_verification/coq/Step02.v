From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (f : R -> R) (x0 : R) : R := f x0.

Theorem v0191_ngq_step02_dirac_and_kesten_step :
  forall (x0 i_t gamma rho F c_i c_j u_i u_j v_i v_j tau sigpi Ftre fstar Delta Ract : R),
    0 < sigpi ->
    (step02_dirac_eval (fun z : R => (z + i_t) * (z + gamma * rho * F)) x0
       = x0 ^ 2 + x0 * (i_t + gamma * rho * F) + i_t * gamma * rho * F) /\
    ((let F_next := i_t + gamma * rho * F in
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
    (let Gw := rho * Delta in
     let Gpi := rho * Delta * Ract / sigpi ^ 2 in
     let Fw := Ftre * Gw in
     let Fpi := fstar * Gpi in
     sigpi ^ 2 * Fw * Fpi = Ftre * fstar * rho ^ 2 * Delta ^ 2 * Ract)).
Proof.
  intros x0 i_t gamma rho F c_i c_j u_i u_j v_i v_j tau sigpi Ftre fstar Delta Ract Hsigpos.
  repeat match goal with |- _ /\ _ => split end.
  - unfold step02_dirac_eval. ring.
  - exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
             i_t gamma rho F c_i c_j u_i u_j v_i v_j tau).
  - simpl.
    assert (Hsig : sigpi <> 0) by lra.
    assert (Hsig2 : sigpi ^ 2 <> 0) by (intro Hsq; apply Hsig; nra).
    field; repeat split; try lra; try nra; try assumption.
Qed.
