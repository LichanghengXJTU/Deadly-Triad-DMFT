From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0124_ngq_step05_trace_Q_parameters :
  forall (B : nat) (F k0 rho Delta Rv : nat -> R) (ka sigpi2 : R),
    0 < sigpi2 ->
    ((1 / INR B) *
       sumN B (fun b =>
         (F b * rho b * Delta b) * (F b * rho b * Delta b))
       =
     (1 / INR B) *
       sumN B (fun b =>
         F b * F b * rho b * rho b * Delta b * Delta b)) /\
    ((1 / INR B) *
       sumN B (fun b =>
         (ka * k0 b * rho b * Delta b * Rv b / sigpi2) *
         (ka * k0 b * rho b * Delta b * Rv b / sigpi2))
       =
     (1 / INR B) *
       sumN B (fun b =>
         ka ^ 2 *
         (k0 b * k0 b * rho b * rho b * Delta b * Delta b *
          Rv b * Rv b / (sigpi2 * sigpi2)))) /\
    ((1 / INR B) *
       sumN B (fun b =>
         (F b * rho b * Delta b) *
         (ka * k0 b * rho b * Delta b * Rv b / sigpi2))
       =
     (1 / INR B) *
       sumN B (fun b =>
         ka * (F b * k0 b * rho b * rho b * Delta b * Delta b *
               Rv b / sigpi2))).
Proof.
  intros B F k0 rho Delta Rv ka sigpi2 Hpos.
  assert (Hsig : sigpi2 <> 0) by lra.
  assert (Hsq_nz : sigpi2 * sigpi2 <> 0).
  { intro Hzero.
    apply Rmult_integral in Hzero.
    destruct Hzero as [H0 | H0]; contradiction. }
  repeat match goal with |- _ /\ _ => split end.
  - assert (HS :
      sumN B (fun b =>
        (F b * rho b * Delta b) * (F b * rho b * Delta b))
      =
      sumN B (fun b =>
        F b * F b * rho b * rho b * Delta b * Delta b)).
    { apply sumN_ext; intros b Hb; ring. }
    rewrite HS; reflexivity.
  - assert (HS :
      sumN B (fun b =>
        (ka * k0 b * rho b * Delta b * Rv b / sigpi2) *
        (ka * k0 b * rho b * Delta b * Rv b / sigpi2))
      =
      sumN B (fun b =>
        ka ^ 2 *
        (k0 b * k0 b * rho b * rho b * Delta b * Delta b *
         Rv b * Rv b / (sigpi2 * sigpi2)))).
    { apply sumN_ext; intros b Hb.
      field; repeat split; try assumption; try lra; try nra. }
    rewrite HS; reflexivity.
  - assert (HS :
      sumN B (fun b =>
        (F b * rho b * Delta b) *
        (ka * k0 b * rho b * Delta b * Rv b / sigpi2))
      =
      sumN B (fun b =>
        ka * (F b * k0 b * rho b * rho b * Delta b * Delta b *
              Rv b / sigpi2))).
    { apply sumN_ext; intros b Hb.
      field; repeat split; try assumption; try lra; try nra. }
    rewrite HS; reflexivity.
Qed.
