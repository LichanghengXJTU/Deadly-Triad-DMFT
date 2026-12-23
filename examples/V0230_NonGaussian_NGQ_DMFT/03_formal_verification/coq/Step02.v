From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0230_ngq_step02_dirac_and_kesten_step :
  forall (x0 c gamma rho Delta Fcur phiFeat psiFeat Ract sigpi iNext : R),
    sigpi <> 0 ->
    dirac_eval (x0 + c) (fun z : R => z - c) = x0 /\
    (Fcur * rho * Delta * phiFeat +
       rho * Delta * Ract * psiFeat / sigpi ^ 2 =
     Fcur * (rho * Delta) * phiFeat +
       (rho * Delta * Ract / sigpi ^ 2) * psiFeat) /\
    (iNext + gamma * rho * Fcur) ^ 2 =
      iNext ^ 2 + 2 * gamma * iNext * rho * Fcur +
      gamma ^ 2 * rho ^ 2 * Fcur ^ 2.
Proof.
  intros x0 c gamma rho Delta Fcur phiFeat psiFeat Ract sigpi iNext Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval. simpl. ring.
  - assert (Hsig2 : sigpi ^ 2 <> 0).
    { intro Hsq. apply Hsig. nra. }
    field; repeat split; try lra; try nra; try assumption; try exact Hsig2.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  iNext gamma rho Fcur 0 0 0 0 0 0 0) as H39.
    cbv zeta in H39.
    destruct H39 as [HF _].
    exact HF.
Qed.
