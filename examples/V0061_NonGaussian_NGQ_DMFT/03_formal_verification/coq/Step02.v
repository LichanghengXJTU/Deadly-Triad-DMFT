From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0061_ngq_step02_dirac_and_kesten_step :
  forall (G : Vec -> Vec -> R) (t1 : Vec) (t2 : Vec -> Vec)
         (i_t gamma rho F : R),
    dirac_eval G (fun H : Vec -> Vec -> R => H t1 (t2 t1)) = G t1 (t2 t1) /\
    (i_t + gamma * rho * F) ^ 2 =
    i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2).
Proof.
  intros G t1 t2 i_t gamma rho F.
  split.
  - unfold dirac_eval; reflexivity.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         i_t gamma rho F 0 0 0 0 0 0 0) as H.
    simpl in H.
    destruct H as [HF _].
    exact HF.
Qed.
