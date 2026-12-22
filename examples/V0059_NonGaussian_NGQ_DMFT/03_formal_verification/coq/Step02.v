From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0059_ngq_step02_dirac_and_kesten_step :
  forall (G : nat -> nat -> R) (t1 : nat) (t2 : nat -> nat)
         (i_t gamma rho F fstar Delta Ract sigpi : R),
    sigpi ^ 2 <> 0 ->
    (dirac_eval G (fun H : nat -> nat -> R => H t1 (t2 t1)) = G t1 (t2 t1)) /\
    ((F * (rho * Delta) + fstar * ((rho * Delta * Ract) / sigpi ^ 2)) * sigpi ^ 2 =
      F * rho * Delta * sigpi ^ 2 + fstar * rho * Delta * Ract) /\
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros G t1 t2 i_t gamma rho F fstar Delta Ract sigpi Hsig2.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold dirac_eval. reflexivity.
  - field; repeat split; try exact Hsig2; try lra; try nra.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         i_t gamma rho F 0 0 0 0 0 0 0) as H.
    cbv zeta in H.
    destruct H as [Hk _].
    exact Hk.
Qed.
