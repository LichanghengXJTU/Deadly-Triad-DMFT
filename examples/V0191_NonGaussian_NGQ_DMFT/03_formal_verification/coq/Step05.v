From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0191_ngq_step05_trace_Q_parameters :
  forall (Nbatch : nat) (B_r eta_w eta_pi sig_pi2 : R)
         (ftr fstar rho delta ract : nat -> R),
    0 < B_r -> 0 < sig_pi2 ->
    (sumN Nbatch
      (fun b =>
        (((eta_w / B_r) * ftr b * rho b * delta b) ^ 2))
     = (eta_w ^ 2 / B_r ^ 2) *
       sumN Nbatch
         (fun b => (ftr b) ^ 2 * (rho b) ^ 2 * (delta b) ^ 2))
    /\ (sumN Nbatch
          (fun b =>
            (((eta_w / B_r) * ftr b * rho b * delta b) *
             ((((eta_pi / B_r) * fstar b * rho b * delta b * ract b) / sig_pi2))))
        = (eta_w * eta_pi / B_r ^ 2) *
          sumN Nbatch
            (fun b =>
              ftr b * fstar b * (rho b) ^ 2 * (delta b) ^ 2 * ract b / sig_pi2))
    /\ (sumN Nbatch
          (fun b =>
            ((((eta_pi / B_r) * fstar b * rho b * delta b * ract b) / sig_pi2) ^ 2))
        = (eta_pi ^ 2 / B_r ^ 2) *
          sumN Nbatch
            (fun b =>
              (fstar b) ^ 2 * (rho b) ^ 2 * (delta b) ^ 2 * (ract b) ^ 2 / sig_pi2 ^ 2)).
Proof.
  intros Nbatch B_r eta_w eta_pi sig_pi2 ftr fstar rho delta ract HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite <- sumN_scale_l.
    apply sumN_ext. intros b Hb.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
  - rewrite <- sumN_scale_l.
    apply sumN_ext. intros b Hb.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
  - rewrite <- sumN_scale_l.
    apply sumN_ext. intros b Hb.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
Qed.
