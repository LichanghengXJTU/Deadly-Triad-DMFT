From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0177_ngq_step02_dirac_and_kesten_step :
  forall (G : nat -> nat -> R) (t1 : nat) (t2 : nat -> nat)
         (i_t gamma rho F : R),
    dirac_eval (t2 t1) (fun s => G t1 s) = G t1 (t2 t1) /\
    (i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2).
Proof.
  intros G t1 t2 i_t gamma rho F.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - reflexivity.
  - assert (H := eq39_kesten_emphatic_trace_step_and_supercritical_l2
                   i_t gamma rho F 0 0 0 0 0 0 0).
    cbv zeta in H.
    destruct H as [Hsq _].
    simpl in Hsq.
    exact Hsq.
Qed.
