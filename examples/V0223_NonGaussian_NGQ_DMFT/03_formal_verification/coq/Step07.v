From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0223_ngq_step07_kernel_span_projection :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * dot N
      (fun k => inv_sN * sumN S (fun t => Phi t k * c t))
      (fun k => Phi s k)
    =
    sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S inv_sN Phi c s.
  unfold dot, gram_from_Phi.

  assert (Hinner1 :
    sumN N
      (fun k =>
        (inv_sN * sumN S (fun t => Phi t k * c t)) * Phi s k)
    =
    inv_sN *
      sumN N
        (fun k =>
          sumN S (fun t => Phi t k * c t) * Phi s k)).
  { rewrite <- (sumN_scale_l N inv_sN
      (fun k => sumN S (fun t => Phi t k * c t) * Phi s k)).
    apply sumN_ext.
    intros k Hk.
    ring. }

  assert (Hstep1 :
    inv_sN *
      sumN N
        (fun k =>
          (inv_sN * sumN S (fun t => Phi t k * c t)) * Phi s k)
    =
    inv_sN * inv_sN *
      sumN N
        (fun k =>
          sumN S (fun t => Phi t k * c t) * Phi s k)).
  { rewrite Hinner1.
    ring. }

  assert (Hinner2 :
    sumN N
      (fun k =>
        sumN S (fun t => Phi t k * c t) * Phi s k)
    =
    sumN N
      (fun k =>
        sumN S (fun t => (Phi t k * c t) * Phi s k))).
  { apply sumN_ext.
    intros k Hk.
    rewrite <- (sumN_scale_r S (Phi s k)
      (fun t => Phi t k * c t)).
    reflexivity. }

  assert (Hstep3 :
    sumN N
      (fun k =>
        sumN S (fun t => (Phi t k * c t) * Phi s k))
    =
    sumN S
      (fun t =>
        sumN N (fun k => (Phi t k * c t) * Phi s k))).
  { apply sumN_comm. }

  assert (Hinner4 : forall t,
    sumN N (fun k => (Phi t k * c t) * Phi s k)
    =
    sumN N (fun k => Phi s k * Phi t k) * c t).
  { intro t.
    rewrite <- (sumN_scale_r N (c t)
      (fun k => Phi s k * Phi t k)).
    apply sumN_ext.
    intros k Hk.
    ring. }

  assert (Hstep4 :
    sumN S
      (fun t =>
        sumN N (fun k => (Phi t k * c t) * Phi s k))
    =
    sumN S
      (fun t =>
        sumN N (fun k => Phi s k * Phi t k) * c t)).
  { apply sumN_ext.
    intros t Ht.
    apply Hinner4. }

  assert (Hstep5 :
    inv_sN * inv_sN *
      sumN S
        (fun t =>
          sumN N (fun k => Phi s k * Phi t k) * c t)
    =
    sumN S
      (fun t =>
        ((inv_sN * inv_sN) *
          sumN N (fun k => Phi s k * Phi t k)) * c t)).
  { rewrite <- (sumN_scale_l S (inv_sN * inv_sN)
      (fun t => sumN N (fun k => Phi s k * Phi t k) * c t)).
    apply sumN_ext.
    intros t Ht.
    ring. }

  rewrite Hstep1.
  rewrite Hinner2.
  rewrite Hstep3.
  rewrite Hstep4.
  exact Hstep5.
Qed.
