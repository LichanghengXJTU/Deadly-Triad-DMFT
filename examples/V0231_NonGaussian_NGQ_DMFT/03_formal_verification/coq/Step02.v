From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0231_ngq_step02_dirac_and_kesten_step :
  forall (Fcur rho Delta sig_pi k0 Ract gamma inext : R),
    sig_pi ^ 2 <> 0 ->
    dirac_eval 0
      (fun _ : R =>
        (Fcur * rho * Delta * sig_pi ^ 2 + k0 * rho * Delta * Ract) / sig_pi ^ 2)
    = Fcur * (rho * Delta) + k0 * (rho * Delta * Ract / sig_pi ^ 2)
    /\
    (inext + gamma * rho * Fcur) ^ 2
    = inext ^ 2 + 2 * gamma * inext * rho * Fcur
      + gamma ^ 2 * rho ^ 2 * Fcur ^ 2.
Proof.
  intros Fcur rho Delta sig_pi k0 Ract gamma inext Hsig.
  assert (Hsig_ne : sig_pi <> 0).
  { intros H0. apply Hsig. rewrite H0. simpl. ring. }
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval; simpl.
    field; try assumption; try lra; try nra.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         inext gamma rho Fcur 0 0 0 0 0 0 0) as Heq.
    destruct Heq as [Hkesten _].
    simpl in Hkesten.
    exact Hkesten.
Qed.
