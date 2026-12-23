From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (x0 : R) (f : R -> R) : R := f x0.

Theorem v0187_ngq_step02_dirac_and_kesten_step :
  forall (f : R -> R)
         (x delta qmu dStar rho DeltaTd sigpi Fcur Ract i_t gamma F : R),
    qmu <> 0 ->
    sigpi <> 0 ->
    (step02_dirac_eval (x + delta) (fun z => f (z - delta)) = f x) /\
    (qmu * ((dStar / qmu) * (rho * DeltaTd)) - dStar * (rho * DeltaTd) = 0) /\
    (sigpi ^ 2 * (Fcur * ((rho * DeltaTd * Ract) / (sigpi ^ 2))) -
       Fcur * rho * DeltaTd * Ract = 0) /\
    ((i_t + gamma * rho * F) ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * F +
       (gamma ^ 2) * (rho ^ 2) * (F ^ 2)).
Proof.
  intros f x delta qmu dStar rho DeltaTd sigpi Fcur Ract i_t gamma F
         Hqmu Hsigpi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold step02_dirac_eval.
    replace (x + delta - delta) with x by ring.
    reflexivity.
  - assert (Hsig_mul : sigpi * sigpi <> 0).
    { intro H0.
      destruct (Rmult_integral _ _ H0) as [H1 | H1]; contradiction. }
    assert (Hsig2 : sigpi ^ 2 <> 0).
    { replace (sigpi ^ 2) with (sigpi * sigpi) by ring.
      exact Hsig_mul. }
    field; repeat split; try exact Hqmu; try exact Hsigpi;
      try exact Hsig2; try exact Hsig_mul; try lra; try nra.
  - assert (Hsig_mul : sigpi * sigpi <> 0).
    { intro H0.
      destruct (Rmult_integral _ _ H0) as [H1 | H1]; contradiction. }
    assert (Hsig2 : sigpi ^ 2 <> 0).
    { replace (sigpi ^ 2) with (sigpi * sigpi) by ring.
      exact Hsig_mul. }
    field; repeat split; try exact Hqmu; try exact Hsigpi;
      try exact Hsig2; try exact Hsig_mul; try lra; try nra.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F 0 0 0 0 0 0 1) as Hall.
    cbv zeta in Hall.
    destruct Hall as [HK _].
    exact HK.
Qed.
