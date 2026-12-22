From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0086_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F : R),
    dirac_eval (i_t + gamma * rho * F) (fun z : R => z ^ 2)
    = i_t ^ 2 + 2 * gamma * i_t * rho * F
      + (gamma ^ 2) * (rho ^ 2) * (F ^ 2).
Proof.
  intros i_t gamma rho F.
  unfold dirac_eval.
  cbn beta.
  pose proof
    (eq39_kesten_emphatic_trace_step_and_supercritical_l2
       i_t gamma rho F 0 0 0 0 0 0 0) as H39.
  cbv zeta in H39.
  destruct H39 as [HF _].
  exact HF.
Qed.
