From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0168_ngq_step05_trace_Q_parameters :
  forall (B : nat) (Ftr feta jw jp : nat -> R),
    sumN B (fun b => Ftr b * Ftr b * (jw b * jw b))
      = sumN B (fun b => (Ftr b * jw b) * (Ftr b * jw b)) /\
    sumN B (fun b => Ftr b * feta b * (jw b * jp b))
      = sumN B (fun b => (Ftr b * jw b) * (feta b * jp b)) /\
    sumN B (fun b => feta b * feta b * (jp b * jp b))
      = sumN B (fun b => (feta b * jp b) * (feta b * jp b)) /\
    sumN B (fun b => (Ftr b * jw b + feta b * jp b) * (Ftr b * jw b + feta b * jp b))
      = sumN B (fun b => Ftr b * Ftr b * (jw b * jw b)
                       + 2 * (Ftr b * feta b * (jw b * jp b))
                       + feta b * feta b * (jp b * jp b)).
Proof.
  intros B Ftr feta jw jp.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply sumN_ext; intros b Hb; ring.
  - apply sumN_ext; intros b Hb; ring.
  - apply sumN_ext; intros b Hb; ring.
  - apply sumN_ext; intros b Hb; ring.
Qed.
