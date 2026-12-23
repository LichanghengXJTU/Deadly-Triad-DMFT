From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0157_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : nat -> R) (s : nat),
    inv_sN *
      sumN N (fun j =>
        Phi s j * (inv_sN * sumN S_cnt (fun s' => Phi s' j * c s')))
    =
    sumN S_cnt (fun s' =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s s' * c s').
Proof.
  intros N S_cnt inv_sN Phi c s.
  unfold gram_from_Phi.
  assert (Hscale1 :
    sumN N (fun j =>
      Phi s j * (inv_sN * sumN S_cnt (fun s' => Phi s' j * c s')))
    =
    inv_sN *
      sumN N (fun j =>
        Phi s j * sumN S_cnt (fun s' => Phi s' j * c s'))).
  { rewrite <- (sumN_scale_l N inv_sN
        (fun j => Phi s j * sumN S_cnt (fun s' => Phi s' j * c s'))).
    apply sumN_ext.
    intros j Hj.
    ring. }
  rewrite Hscale1.
  replace
    (inv_sN *
      (inv_sN *
        sumN N (fun j =>
          Phi s j * sumN S_cnt (fun s' => Phi s' j * c s'))))
    with
    ((inv_sN * inv_sN) *
        sumN N (fun j =>
          Phi s j * sumN S_cnt (fun s' => Phi s' j * c s')))
    by ring.
  assert (HY :
    sumN N (fun j =>
      Phi s j * sumN S_cnt (fun s' => Phi s' j * c s'))
    =
    sumN S_cnt (fun s' =>
      sumN N (fun j => Phi s j * (Phi s' j * c s')))).
  { transitivity
      (sumN N (fun j =>
        sumN S_cnt (fun s' => Phi s j * (Phi s' j * c s')))).
    - apply sumN_ext.
      intros j Hj.
      symmetry.
      apply (sumN_scale_l S_cnt (Phi s j)
        (fun s' => Phi s' j * c s')).
    - apply (sumN_comm N S_cnt
        (fun j s' => Phi s j * (Phi s' j * c s'))). }
  rewrite HY.
  assert (HinnerS : forall s' : nat,
    sumN N (fun j => Phi s j * (Phi s' j * c s'))
    =
    (sumN N (fun j => Phi s j * Phi s' j)) * c s').
  { intro s'.
    transitivity
      (sumN N (fun j => (Phi s j * Phi s' j) * c s')).
    - apply sumN_ext.
      intros j Hj.
      ring.
    - apply (sumN_scale_r N (c s')
        (fun j => Phi s j * Phi s' j)). }
  assert (HZ :
    sumN S_cnt (fun s' =>
      sumN N (fun j => Phi s j * (Phi s' j * c s')))
    =
    sumN S_cnt (fun s' =>
      (sumN N (fun j => Phi s j * Phi s' j)) * c s')).
  { apply sumN_ext.
    intros s' Hs'.
    apply (HinnerS s'). }
  rewrite HZ.
  rewrite <- (sumN_scale_l S_cnt (inv_sN * inv_sN)
    (fun s' => (sumN N (fun j => Phi s j * Phi s' j)) * c s')).
  apply sumN_ext.
  intros s' Hs'.
  ring.
Qed.
