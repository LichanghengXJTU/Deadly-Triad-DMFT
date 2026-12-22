From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0091_ngq_step05_trace_Q_parameters :
  forall (B : nat) (invB : R)
         (kc ka chi_w chi_pi : nat -> R),
    (invB * sumN B
      (fun b : nat =>
         (kc b * chi_w b) * (kc b * chi_w b)
         + (ka b * chi_pi b) * (ka b * chi_pi b)
         + (kc b * chi_w b) * (ka b * chi_pi b))
     =
     invB * sumN B (fun b : nat => kc b * kc b * chi_w b * chi_w b)
     + invB * sumN B (fun b : nat => ka b * ka b * chi_pi b * chi_pi b)
     + invB * sumN B (fun b : nat => kc b * ka b * chi_w b * chi_pi b))
    /\
    (invB * sumN B
      (fun b : nat =>
         (kc b * chi_w b) * (kc b * chi_w b)
         + (ka b * chi_pi b) * (ka b * chi_pi b))
     =
     invB * sumN B (fun b : nat => kc b * kc b * chi_w b * chi_w b)
     + invB * sumN B (fun b : nat => ka b * ka b * chi_pi b * chi_pi b)).
Proof.
  intros B invB kc ka chi_w chi_pi.
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hdecomp :
      sumN B
        (fun b : nat =>
           (kc b * chi_w b) * (kc b * chi_w b)
           + (ka b * chi_pi b) * (ka b * chi_pi b)
           + (kc b * chi_w b) * (ka b * chi_pi b))
      =
      sumN B (fun b : nat => (kc b * chi_w b) * (kc b * chi_w b))
      + sumN B (fun b : nat => (ka b * chi_pi b) * (ka b * chi_pi b))
      + sumN B (fun b : nat => (kc b * chi_w b) * (ka b * chi_pi b))).
    { do 2 rewrite sumN_plus. reflexivity. }
    assert (Hw :
      sumN B (fun b : nat => (kc b * chi_w b) * (kc b * chi_w b))
      = sumN B (fun b : nat => kc b * kc b * chi_w b * chi_w b)).
    { apply sumN_ext. intros b Hb. ring. }
    assert (Hpi :
      sumN B (fun b : nat => (ka b * chi_pi b) * (ka b * chi_pi b))
      = sumN B (fun b : nat => ka b * ka b * chi_pi b * chi_pi b)).
    { apply sumN_ext. intros b Hb. ring. }
    assert (Hwp :
      sumN B (fun b : nat => (kc b * chi_w b) * (ka b * chi_pi b))
      = sumN B (fun b : nat => kc b * ka b * chi_w b * chi_pi b)).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hdecomp, Hw, Hpi, Hwp. ring.
  - assert (Hdiag :
      sumN B
        (fun b : nat =>
           (kc b * chi_w b) * (kc b * chi_w b)
           + (ka b * chi_pi b) * (ka b * chi_pi b))
      =
      sumN B (fun b : nat => (kc b * chi_w b) * (kc b * chi_w b))
      + sumN B (fun b : nat => (ka b * chi_pi b) * (ka b * chi_pi b))).
    { apply sumN_plus. }
    assert (Hw :
      sumN B (fun b : nat => (kc b * chi_w b) * (kc b * chi_w b))
      = sumN B (fun b : nat => kc b * kc b * chi_w b * chi_w b)).
    { apply sumN_ext. intros b Hb. ring. }
    assert (Hpi :
      sumN B (fun b : nat => (ka b * chi_pi b) * (ka b * chi_pi b))
      = sumN B (fun b : nat => ka b * ka b * chi_pi b * chi_pi b)).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hdiag, Hw, Hpi. ring.
Qed.
