From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (x : R) : Prop := x = 0.

Theorem v0228_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F F_next fstar rho_b Delta Fnb Ract sigpi2 : R),
    0 < sigpi2 ->
    step02_dirac_eval (F_next - (i_t + gamma * rho * F)) ->
    let Gw := rho_b * Delta in
    let Gpi := rho_b * Delta * Ract / sigpi2 in
    let Fwmod := (fstar * rho_b) * Delta in
    let Fpimod := (Fnb * rho_b * Delta * Ract) / sigpi2 in
    (Fwmod = fstar * Gw) /\
    (Fpimod = Fnb * Gpi) /\
    (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)).
Proof.
  intros i_t gamma rho F F_next fstar rho_b Delta Fnb Ract sigpi2 Hsig Hdirac.
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - ring.
  - field; repeat split; try lra; try nra; try (apply Rgt_not_eq; lra).
  - unfold step02_dirac_eval in Hdirac.
    assert (HFupd : F_next = i_t + gamma * rho * F) by lra.
    pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho F 0 0 0 0 0 0 0) as H39.
    cbv zeta in H39.
    destruct H39 as [Hsq _].
    rewrite HFupd.
    exact Hsq.
Qed.
