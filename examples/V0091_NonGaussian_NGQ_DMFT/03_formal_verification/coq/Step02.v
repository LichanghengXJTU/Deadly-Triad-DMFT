From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0091_ngq_step02_dirac_and_kesten_step :
  forall (sig_pi rho Fcur gam inext xval DeltaVal Ract : R),
    sig_pi <> 0 ->
    (dirac_eval
       (fun x : R => rho * DeltaVal * (1 + x / 2 + Fcur * Ract / sig_pi ^ 2))
       (fun phi : R -> R => phi xval)
     = rho * DeltaVal * (1 + xval / 2 + Fcur * Ract / sig_pi ^ 2))
    /\
    (rho * DeltaVal * (1 + xval / 2)
       + Fcur * (rho * DeltaVal * Ract / sig_pi ^ 2)
     = rho * DeltaVal * ((1 + xval / 2) + Fcur * Ract / sig_pi ^ 2))
    /\
    ((inext + gam * rho * Fcur) ^ 2
     = inext ^ 2 + 2 * gam * inext * rho * Fcur + gam ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros sig_pi rho Fcur gam inext xval DeltaVal Ract Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold dirac_eval. reflexivity.
  - assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro Hsq. apply Hsig. nra. }
    field; repeat match goal with |- _ /\ _ => split end;
      try lra; try exact Hsig2; try exact Hsig.
  - assert (H39 := eq39_kesten_emphatic_trace_step_and_supercritical_l2
              inext gam rho Fcur 0 0 0 0 0 0 0).
    simpl in H39.
    destruct H39 as [HKesten _].
    exact HKesten.
Qed.
