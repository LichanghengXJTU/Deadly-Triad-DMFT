From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0162_ngq_step02_dirac_and_kesten_step :
  forall (g : R -> R) (x i_next gamma rho Fst : R),
    dirac_eval (fun h : R -> R => h x) (fun F : (R -> R) -> R => F g) = g x /\
    (i_next + gamma * rho * Fst) ^ 2 =
      i_next ^ 2 + 2 * gamma * i_next * rho * Fst
      + (gamma ^ 2) * (rho ^ 2) * (Fst ^ 2).
Proof.
  intros g x i_next gamma rho Fst.
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval; reflexivity.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         i_next gamma rho Fst 0 0 0 0 0 0 0) as Heq39.
    cbv zeta in Heq39.
    destruct Heq39 as [HKesten _].
    exact HKesten.
Qed.
