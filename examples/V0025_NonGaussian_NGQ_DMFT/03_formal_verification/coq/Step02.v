From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0025_ngq_step02_dirac_and_kesten_step :
  forall (k0 rho Delta sig_pi Ract Fcur i_next gamma : R),
    sig_pi <> 0 ->
    let forceCommon :=
      (k0 * rho * Delta * sig_pi ^ 2 + Fcur * rho * Delta * Ract) / sig_pi ^ 2 in
    let forceBase :=
      k0 * (rho * Delta) + Fcur * (rho * Delta * Ract / sig_pi ^ 2) in
    forceCommon = forceBase /\
    dirac_eval (fun x : R => (i_next + gamma * rho * x) ^ 2)
      (fun G : R -> R => G Fcur) =
    i_next ^ 2 + 2 * gamma * i_next * rho * Fcur + gamma ^ 2 * rho ^ 2 * Fcur ^ 2.
Proof.
  intros k0 rho Delta sig_pi Ract Fcur i_next gamma Hsig.
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro Hzero. apply Hsig. nra. }
    field.
    repeat split; try assumption; try lra.
  - unfold dirac_eval.
    cbv beta.
    pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_next gamma rho Fcur 0 0 0 0 0 0 0) as Heq39.
    cbv zeta in Heq39.
    destruct Heq39 as [HKesten _].
    exact HKesten.
Qed.
