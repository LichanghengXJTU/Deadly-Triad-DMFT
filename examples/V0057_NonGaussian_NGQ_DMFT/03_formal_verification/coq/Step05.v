From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_Qww (B : nat) (invB : R) (kc qw : nat -> R) : R :=
  invB * sumN B (fun b => (kc b * qw b) * (kc b * qw b)).

Definition Step05_Qpp (B : nat) (invB : R) (ka qp : nat -> R) : R :=
  invB * sumN B (fun b => (ka b * qp b) * (ka b * qp b)).

Definition Step05_Qwp (B : nat) (invB : R) (kc ka qw qp : nat -> R) : R :=
  invB * sumN B (fun b => (kc b * qw b) * (ka b * qp b)).

Definition Step05_Qpair (B : nat) (invB : R) (kc ka qw qp : nat -> R) : R :=
  Step05_Qww B invB kc qw
  + 2 * Step05_Qwp B invB kc ka qw qp
  + Step05_Qpp B invB ka qp.

Definition Step05_Qcomb (B : nat) (invB : R) (kc ka qw qp : nat -> R) : R :=
  invB * sumN B (fun b =>
    (kc b * qw b + ka b * qp b) * (kc b * qw b + ka b * qp b)).

Theorem v0057_ngq_step05_trace_Q_parameters :
  forall (B : nat) (invB : R) (kc ka qw qp : nat -> R),
    Step05_Qww B invB kc qw =
      invB * sumN B (fun b => kc b ^ 2 * qw b ^ 2) /\
    Step05_Qwp B invB kc ka qw qp =
      invB * sumN B (fun b => kc b * ka b * qw b * qp b) /\
    Step05_Qpp B invB ka qp =
      invB * sumN B (fun b => ka b ^ 2 * qp b ^ 2) /\
    Step05_Qpair B invB kc ka qw qp =
      Step05_Qcomb B invB kc ka qw qp.
Proof.
  intros B invB kc ka qw qp.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold Step05_Qww.
    f_equal.
    apply sumN_ext.
    intros b Hb.
    ring.
  - unfold Step05_Qwp.
    f_equal.
    apply sumN_ext.
    intros b Hb.
    ring.
  - unfold Step05_Qpp.
    f_equal.
    apply sumN_ext.
    intros b Hb.
    ring.
  - unfold Step05_Qpair, Step05_Qww, Step05_Qwp, Step05_Qpp, Step05_Qcomb.
    assert (Hsum :
      sumN B (fun b => (kc b * qw b) * (kc b * qw b))
      + 2 * sumN B (fun b => (kc b * qw b) * (ka b * qp b))
      + sumN B (fun b => (ka b * qp b) * (ka b * qp b))
      = sumN B (fun b =>
          (kc b * qw b + ka b * qp b) * (kc b * qw b + ka b * qp b))).
    {
      rewrite <- (sumN_scale_l B 2
        (fun b => (kc b * qw b) * (ka b * qp b))).
      rewrite <- (sumN_plus B
        (fun b => (kc b * qw b) * (kc b * qw b))
        (fun b => 2 * ((kc b * qw b) * (ka b * qp b)))).
      rewrite <- (sumN_plus B
        (fun b => (kc b * qw b) * (kc b * qw b)
                + 2 * ((kc b * qw b) * (ka b * qp b)))
        (fun b => (ka b * qp b) * (ka b * qp b))).
      apply sumN_ext.
      intros b Hb.
      ring.
    }
    assert (Hfac :
      invB * sumN B (fun b => (kc b * qw b) * (kc b * qw b))
      + 2 * (invB * sumN B (fun b => (kc b * qw b) * (ka b * qp b)))
      + invB * sumN B (fun b => (ka b * qp b) * (ka b * qp b))
      = invB * (
          sumN B (fun b => (kc b * qw b) * (kc b * qw b))
          + 2 * sumN B (fun b => (kc b * qw b) * (ka b * qp b))
          + sumN B (fun b => (ka b * qp b) * (ka b * qp b)))) by ring.
    rewrite Hfac.
    rewrite Hsum.
    reflexivity.
Qed.
