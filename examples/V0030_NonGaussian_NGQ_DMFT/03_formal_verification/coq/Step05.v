From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0030_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka rho Delta Rr : nat -> R)
         (sig_pi2 : R) (K : nat -> nat -> R),
    sig_pi2 <> 0 ->
    sumN B (fun b => sumN B (fun c =>
      (kc b * rho b * Delta b) * (kc c * rho c * Delta c) * K b c))
    + sumN B (fun b => sumN B (fun c =>
      (ka b * rho b * Delta b * Rr b / sig_pi2) *
      (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))
    + 2 * sumN B (fun b => sumN B (fun c =>
      (kc b * rho b * Delta b) *
      (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))
    =
    sumN B (fun b => sumN B (fun c =>
      (kc b * kc c * rho b * rho c * Delta b * Delta c * K b c)
      + (ka b * ka c * rho b * rho c * Delta b * Delta c * Rr b * Rr c /
          (sig_pi2 * sig_pi2) * K b c)
      + 2 * (kc b * ka c * rho b * rho c * Delta b * Delta c * Rr c /
          sig_pi2 * K b c))).
Proof.
  intros B kc ka rho Delta Rr sig_pi2 K Hs.
  assert (Hs2 : sig_pi2 * sig_pi2 <> 0)
    by (intro H; destruct (Rmult_integral sig_pi2 sig_pi2 H) as [H1|H2];
        apply Hs; assumption).
  rewrite <- (sumN_plus B
    (fun b => sumN B (fun c =>
      (kc b * rho b * Delta b) * (kc c * rho c * Delta c) * K b c))
    (fun b => sumN B (fun c =>
      (ka b * rho b * Delta b * Rr b / sig_pi2) *
      (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))).
  rewrite <- (sumN_scale_l B 2
    (fun b => sumN B (fun c =>
      (kc b * rho b * Delta b) *
      (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))).
  rewrite <- (sumN_plus B
    (fun b => sumN B (fun c =>
      (kc b * rho b * Delta b) * (kc c * rho c * Delta c) * K b c)
      + sumN B (fun c =>
      (ka b * rho b * Delta b * Rr b / sig_pi2) *
      (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))
    (fun b => 2 * sumN B (fun c =>
      (kc b * rho b * Delta b) *
      (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))).
  apply sumN_ext; intros b Hb.
  rewrite <- (sumN_plus B
    (fun c => (kc b * rho b * Delta b) * (kc c * rho c * Delta c) * K b c)
    (fun c => (ka b * rho b * Delta b * Rr b / sig_pi2) *
              (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c)).
  rewrite <- (sumN_scale_l B 2
    (fun c => (kc b * rho b * Delta b) *
              (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c)).
  rewrite <- (sumN_plus B
    (fun c => (kc b * rho b * Delta b) * (kc c * rho c * Delta c) * K b c
              + (ka b * rho b * Delta b * Rr b / sig_pi2) *
                (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c)
    (fun c => 2 * ((kc b * rho b * Delta b) *
              (ka c * rho c * Delta c * Rr c / sig_pi2) * K b c))).
  apply sumN_ext; intros c Hc.
  field; repeat split; try assumption; try lra.
Qed.
