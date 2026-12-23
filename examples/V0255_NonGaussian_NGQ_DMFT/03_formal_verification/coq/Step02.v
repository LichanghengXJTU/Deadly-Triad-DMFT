From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0255_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (w : Vec) (i_t gamma rho F : R),
    (dirac_eval (fun x : R => dot N w (fun j : nat => w j) + x - x)
                (fun f : R -> R => f (i_t + gamma * rho * F))
       = dot N w (fun j : nat => w j))
    /\
    ((i_t + gamma * rho * F) ^ 2
       = i_t ^ 2 + 2 * gamma * i_t * rho * F
         + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)).
Proof.
  intros N w i_t gamma rho F.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold dirac_eval.
    simpl.
    ring.
  - exact (proj1 (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                   i_t gamma rho F 0 0 0 0 0 0 0)).
Qed.
