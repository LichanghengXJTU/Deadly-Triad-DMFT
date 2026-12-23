From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0238_ngq_step02_dirac_and_kesten_step :
  forall (rho Delta Ract sig_pi2 f_eta F_cur i_t gamma F : R),
    ((f_eta * rho * Delta - f_eta * (rho * Delta)) ^ 2 +
     (F_cur * rho * Delta * Ract / sig_pi2 -
      F_cur * (rho * Delta * Ract / sig_pi2)) ^ 2 = 0) /\
    ((i_t + gamma * rho * F) ^ 2 =
     i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros rho Delta Ract sig_pi2 f_eta F_cur i_t gamma F.
  try pose (dirac_eval) as Hdirac.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold Rdiv; ring.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F 0 0 0 0 0 0 0) as H39.
    cbn zeta in H39.
    destruct H39 as [Hk _].
    exact Hk.
Qed.
