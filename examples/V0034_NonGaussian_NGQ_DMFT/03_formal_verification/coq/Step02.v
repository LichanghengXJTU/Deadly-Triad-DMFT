From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0034_ngq_step02_dirac_and_kesten_step :
  forall (Spi Smu sigpi Delta Fcur fstar Ract xi gamma i_t : R),
    Smu <> 0 ->
    sigpi <> 0 ->
    let rho := (Spi / Smu) * exp (xi ^ 2 / 2 - Ract ^ 2 / (2 * sigpi ^ 2)) in
    let Gw := rho * Delta in
    let Gpi := rho * Delta * Ract / (sigpi ^ 2) in
    let Fw := Fcur * Gw in
    let Fpi := fstar * Gpi in
    (Fw = Fcur * ((Spi / Smu) * Delta *
       exp (xi ^ 2 / 2 - Ract ^ 2 / (2 * sigpi ^ 2)))) /\
    (Fpi = fstar * ((Spi / Smu) * Delta * (Ract / (sigpi ^ 2)) *
       exp (xi ^ 2 / 2 - Ract ^ 2 / (2 * sigpi ^ 2)))) /\
    ((Fw - Fcur * ((Spi / Smu) * Delta *
        exp (xi ^ 2 / 2 - Ract ^ 2 / (2 * sigpi ^ 2)))) +
     (sigpi ^ 2) *
       (Fpi - fstar * ((Spi / Smu) * Delta * (Ract / (sigpi ^ 2)) *
          exp (xi ^ 2 / 2 - Ract ^ 2 / (2 * sigpi ^ 2)))) = 0) /\
    ((i_t + gamma * rho * Fcur) ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * Fcur +
       gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros Spi Smu sigpi Delta Fcur fstar Ract xi gamma i_t HSmu Hsig.
  cbv zeta.
  assert (Hsig2 : sigpi ^ 2 <> 0).
  { intro H0.
    assert (Hsig_mul : sigpi * sigpi = 0).
    { replace (sigpi * sigpi) with (sigpi ^ 2) by ring.
      exact H0. }
    apply Rmult_integral in Hsig_mul.
    destruct Hsig_mul as [Hbad | Hbad]; contradiction.
  }
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         i_t gamma
         ((Spi / Smu) * exp (xi ^ 2 / 2 - Ract ^ 2 / (2 * sigpi ^ 2)))
         Fcur 0 0 0 0 0 0 0) as Heq39.
    cbv zeta in Heq39.
    destruct Heq39 as [HKesten _].
    exact HKesten.
Qed.
