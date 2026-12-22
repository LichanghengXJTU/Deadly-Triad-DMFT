From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0111_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F Delta Rract sig_pi ftrace kc : R),
    kc = 1 ->
    (kc * (rho * Delta) = rho * Delta) /\
    (ftrace * (rho * Delta * Rract / sig_pi ^ 2) =
     ftrace * rho * Delta * Rract / sig_pi ^ 2) /\
    ((i_t + gamma * rho * F) ^ 2 =
     i_t ^ 2 + 2 * gamma * i_t * rho * F +
     gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros i_t gamma rho F Delta Rract sig_pi ftrace kc Hkc.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite Hkc. ring.
  - unfold Rdiv. ring.
  - destruct (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F 0 0 0 0 0 0 0) as [Hs _].
    exact Hs.
Qed.
