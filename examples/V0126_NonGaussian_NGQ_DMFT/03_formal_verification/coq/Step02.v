From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0126_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (w phi phi' : Vec) (r gamma rho F i_t D : R),
    D = r + gamma * (dot N w phi' / sqrt (INR N)) - (dot N w phi / sqrt (INR N)) ->
    dirac_eval (fun x : R => rho * D + x)
               (fun g : R -> R => g (D - r - gamma * (dot N w phi' / sqrt (INR N)) + (dot N w phi / sqrt (INR N)))) = rho * D
    /\ (i_t + gamma * rho * F) ^ 2 =
         i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2.
Proof.
  intros N w phi phi' r gamma rho F i_t D HD.
  set (fc := dot N w phi / sqrt (INR N)).
  set (fn := dot N w phi' / sqrt (INR N)).
  assert (HD' : D = r + gamma * fn - fc) by (unfold fc, fn; exact HD).
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval.
    simpl.
    rewrite HD'.
    ring.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho F 0 0 0 0 0 0 0) as H39.
    cbn zeta in H39.
    destruct H39 as [HK _].
    exact HK.
Qed.
