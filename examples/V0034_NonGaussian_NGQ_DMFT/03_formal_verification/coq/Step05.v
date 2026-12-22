From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_vec2 (a b : R) : Vec :=
  fun j : nat =>
    match j with
    | O => a
    | S _ => b
    end.

Definition Step05_matvec2 (kc ka kww kwp kpp : R) : Vec :=
  fun j : nat =>
    match j with
    | O => kc * kww + ka * kwp
    | S _ => kc * kwp + ka * kpp
    end.

Definition Step05_quadratic (kc ka kww kwp kpp : R) : R :=
  dot 2 (Step05_vec2 kc ka) (Step05_matvec2 kc ka kww kwp kpp).

Definition Step05_factor (kc ka kww kwp kpp : R) : R :=
  kc ^ 2 * kww + 2 * kc * ka * kwp + ka ^ 2 * kpp.

Theorem v0034_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka kww kwp kpp : nat -> R),
    sumN B (fun b => Step05_quadratic (kc b) (ka b) (kww b) (kwp b) (kpp b))
    = sumN B (fun b => Step05_factor (kc b) (ka b) (kww b) (kwp b) (kpp b)).
Proof.
  intros B kc ka kww kwp kpp.
  apply sumN_ext.
  intros b Hb.
  unfold Step05_quadratic, Step05_factor, dot,
         Step05_vec2, Step05_matvec2.
  cbn.
  ring.
Qed.
