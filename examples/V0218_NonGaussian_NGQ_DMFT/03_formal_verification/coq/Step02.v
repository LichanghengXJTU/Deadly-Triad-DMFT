From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0218_ngq_step02_dirac_and_kesten_step :
  forall (rho Delta Ract sig_pi2 Ftr Fcur inext gamma : R),
    sig_pi2 <> 0 ->
    (rho * Delta + sig_pi2 * (Ftr * (rho * Delta * Ract / sig_pi2)) =
     rho * Delta + Ftr * rho * Delta * Ract) /\
    ((inext + gamma * rho * Fcur) ^ 2 =
     inext ^ 2 + 2 * gamma * inext * rho * Fcur + gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros rho Delta Ract sig_pi2 Ftr Fcur inext gamma Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - field; repeat split; try lra; try nra; try assumption.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         inext gamma rho Fcur 0 0 0 0 0 0 0) as Heq.
    simpl in Heq.
    destruct Heq as [Hk _].
    exact Hk.
Qed.
