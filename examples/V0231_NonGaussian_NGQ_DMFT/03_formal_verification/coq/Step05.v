From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0231_ngq_step05_trace_Q_parameters :
  forall (B : nat) (F rho Delta k0 Rf : nat -> R)
         (K : nat -> nat -> R) (sig_pi2 inv_sig : R),
    inv_sig = / sig_pi2 ->
    ( sumN B (fun b =>
        sumN B (fun c =>
          (F b * rho b * Delta b) *
          (F c * rho c * Delta c) * K b c))
      = sumN B (fun b =>
        sumN B (fun c =>
          (F b * F c * rho b * rho c * Delta b * Delta c) * K b c)) ) /\
    ( sumN B (fun b =>
        sumN B (fun c =>
          (k0 b * rho b * Delta b * (Rf b * inv_sig)) *
          (k0 c * rho c * Delta c * (Rf c * inv_sig)) * K b c))
      = sumN B (fun b =>
        sumN B (fun c =>
          (k0 b * k0 c * rho b * rho c * Delta b * Delta c *
           (Rf b * Rf c * (inv_sig * inv_sig))) * K b c)) ) /\
    ( (1 / 2) * sumN B (fun b =>
        sumN B (fun c =>
          ((F b * rho b * Delta b) *
           (k0 c * rho c * Delta c * (Rf c * inv_sig)) +
           (k0 b * rho b * Delta b * (Rf b * inv_sig)) *
           (F c * rho c * Delta c)) * K b c))
      = (1 / 2) * sumN B (fun b =>
        sumN B (fun c =>
          (F b * k0 c * rho b * rho c * Delta b * Delta c *
             (Rf c * inv_sig) +
           k0 b * F c * rho b * rho c * Delta b * Delta c *
             (Rf b * inv_sig)) * K b c)) ).
Proof.
  intros B F rho Delta k0 Rf K sig_pi2 inv_sig Hinv.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - assert (Hsum :
      sumN B (fun b =>
        sumN B (fun c =>
          ((F b * rho b * Delta b) *
           (k0 c * rho c * Delta c * (Rf c * inv_sig)) +
           (k0 b * rho b * Delta b * (Rf b * inv_sig)) *
           (F c * rho c * Delta c)) * K b c))
      =
      sumN B (fun b =>
        sumN B (fun c =>
          (F b * k0 c * rho b * rho c * Delta b * Delta c *
             (Rf c * inv_sig) +
           k0 b * F c * rho b * rho c * Delta b * Delta c *
             (Rf b * inv_sig)) * K b c))).
    { apply sumN_ext; intros b Hb.
      apply sumN_ext; intros c Hc.
      ring. }
    rewrite Hsum.
    reflexivity.
Qed.
