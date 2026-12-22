From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0098_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka rho Del Act : nat -> R)
         (K : nat -> nat -> R) (sig_pi : R),
    sig_pi <> 0 ->
    (sumN B (fun b => sumN B (fun d =>
        (kc b * rho b * Del b) * (kc d * rho d * Del d) * K b d))
     =
     sumN B (fun b => sumN B (fun d =>
        (kc b * kc d) * (rho b * rho d * Del b * Del d * K b d))))
    /\
    (sumN B (fun b => sumN B (fun d =>
        (ka b * rho b * Del b * Act b / sig_pi ^ 2) *
        (ka d * rho d * Del d * Act d / sig_pi ^ 2) * K b d))
     =
     sumN B (fun b => sumN B (fun d =>
        (ka b * ka d) *
        (rho b * rho d * Del b * Del d * Act b * Act d * K b d / sig_pi ^ 4))))
    /\
    (sumN B (fun b => sumN B (fun d =>
        (kc b * rho b * Del b) *
        (ka d * rho d * Del d * Act d / sig_pi ^ 2) * K b d))
     =
     sumN B (fun b => sumN B (fun d =>
        (kc b * ka d) *
        (rho b * rho d * Del b * Del d * Act d * K b d / sig_pi ^ 2)))).
Proof.
  intros B kc ka rho Del Act K sig_pi Hsig.
  assert (Hs2 : sig_pi ^ 2 <> 0) by (apply pow_nonzero; exact Hsig).
  assert (Hs4 : sig_pi ^ 4 <> 0) by (apply pow_nonzero; exact Hsig).
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    field; repeat split; try exact Hsig; try exact Hs2; try exact Hs4; try nra; try lra.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    field; repeat split; try exact Hsig; try exact Hs2; try exact Hs4; try nra; try lra.
Qed.
