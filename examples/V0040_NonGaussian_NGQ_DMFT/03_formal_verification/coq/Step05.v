From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0040_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka kf : R)
         (Tw Tpi Teta fw fpi feta : nat -> R),
    (0 < B)%nat ->
    (forall b, (b < B)%nat -> Tw b = kc * fw b) ->
    (forall b, (b < B)%nat -> Tpi b = ka * fpi b) ->
    (forall b, (b < B)%nat -> Teta b = kf * feta b) ->
    sumN B (fun b =>
      Tw b * Tw b + Tpi b * Tpi b + Teta b * Teta b +
      Tw b * Tpi b + Tw b * Teta b + Tpi b * Teta b)
    =
    kc * kc * sumN B (fun b => fw b * fw b) +
    ka * ka * sumN B (fun b => fpi b * fpi b) +
    kf * kf * sumN B (fun b => feta b * feta b) +
    kc * ka * sumN B (fun b => fw b * fpi b) +
    kc * kf * sumN B (fun b => fw b * feta b) +
    ka * kf * sumN B (fun b => fpi b * feta b).
Proof.
  intros B kc ka kf Tw Tpi Teta fw fpi feta HB HTw HTpi HTeta.
  transitivity
    (sumN B (fun b =>
      (kc * kc) * (fw b * fw b) +
      (ka * ka) * (fpi b * fpi b) +
      (kf * kf) * (feta b * feta b) +
      (kc * ka) * (fw b * fpi b) +
      (kc * kf) * (fw b * feta b) +
      (ka * kf) * (fpi b * feta b))).
  - apply sumN_ext.
    intros b Hb.
    rewrite (HTw b Hb), (HTpi b Hb), (HTeta b Hb).
    ring.
  - repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    ring.
Qed.
