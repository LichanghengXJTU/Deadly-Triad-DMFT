From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0248_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F Delta Ract sig_pi kzero Fcur : R),
    kzero <> 0 ->
    Fcur <> 0 ->
    sig_pi <> 0 ->
    (dirac_eval
       (fun x : R => (kzero * (rho * Delta)) / kzero + x)
       (fun g : R -> R => g 0) = rho * Delta) /\
    (((kzero * (rho * Delta)) / kzero - rho * Delta) ^ 2 +
     ((Fcur * (rho * Delta * Ract / sig_pi ^ 2)) / Fcur -
      rho * Delta * Ract / sig_pi ^ 2) ^ 2 = 0) /\
    ((i_t + gamma * rho * F) ^ 2 =
     i_t ^ 2 + 2 * gamma * i_t * rho * F +
     gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros i_t gamma rho F Delta Ract sig_pi kzero Fcur Hk HF Hsig.
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply pow_nonzero; exact Hsig).
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval. simpl.
    field; exact Hk.
  - assert (H1 : (kzero * (rho * Delta)) / kzero - rho * Delta = 0).
    { field; exact Hk. }
    assert (H2 : (Fcur * (rho * Delta * Ract / sig_pi ^ 2)) / Fcur -
                 rho * Delta * Ract / sig_pi ^ 2 = 0).
    { field; repeat split; try assumption. }
    rewrite H1, H2. ring.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F 0 0 0 0 0 0 0) as H39.
    simpl in H39.
    destruct H39 as [HKesten _].
    exact HKesten.
Qed.
