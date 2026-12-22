From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0058_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F theta_next w_next : R) (f : R -> R -> R),
    dirac_eval
      (fun w : R => dirac_eval (fun th : R => f w th) (fun g : R -> R => g theta_next))
      (fun g : R -> R => g w_next)
      = f w_next theta_next
    /\ (i_t + gamma * rho * F) ^ 2
       = i_t ^ 2 + 2 * gamma * i_t * rho * F
         + gamma ^ 2 * rho ^ 2 * F ^ 2.
Proof.
  intros i_t gamma rho F theta_next w_next f.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold dirac_eval. reflexivity.
  - exact (proj1 (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                    i_t gamma rho F 0 0 0 0 0 0 0)).
Qed.
