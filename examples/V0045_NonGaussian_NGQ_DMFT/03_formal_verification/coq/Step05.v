From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0045_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : R)
         (F aw ap : nat -> R) (Dbb : nat -> nat -> R),
  (sumN B (fun b => sumN B (fun bp =>
      (kc * aw b) * (kc * aw bp) * Dbb b bp))
   = sumN B (fun b =>
      kc ^ 2 * aw b * sumN B (fun bp => aw bp * Dbb b bp)))
  /\
  (sumN B (fun b => sumN B (fun bp =>
      (ka * F b * ap b) * (ka * F bp * ap bp) * Dbb b bp))
   = sumN B (fun b =>
      ka ^ 2 * (F b * ap b) * sumN B (fun bp => F bp * ap bp * Dbb b bp)))
  /\
  (sumN B (fun b => sumN B (fun bp =>
      (kc * aw b) * (ka * F bp * ap bp) * Dbb b bp))
   = sumN B (fun b =>
      kc * aw b * sumN B (fun bp => ka * F bp * ap bp * Dbb b bp))).
Proof.
  intros B kc ka F aw ap Dbb.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext; intros b Hb.
    transitivity (sumN B (fun bp =>
      (kc ^ 2 * aw b) * (aw bp * Dbb b bp))).
    + apply sumN_ext; intros bp Hbp; ring.
    + rewrite sumN_scale_l; reflexivity.
  - apply sumN_ext; intros b Hb.
    transitivity (sumN B (fun bp =>
      (ka ^ 2 * (F b * ap b)) * (F bp * ap bp * Dbb b bp))).
    + apply sumN_ext; intros bp Hbp; ring.
    + rewrite sumN_scale_l; reflexivity.
  - apply sumN_ext; intros b Hb.
    transitivity (sumN B (fun bp =>
      (kc * aw b) * (ka * F bp * ap bp * Dbb b bp))).
    + apply sumN_ext; intros bp Hbp; ring.
    + rewrite sumN_scale_l; reflexivity.
Qed.
