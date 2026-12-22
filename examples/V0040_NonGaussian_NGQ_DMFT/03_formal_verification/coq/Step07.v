From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0040_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_N scale inv_sqrtN : R)
         (Phi : Mat) (w c : Vec),
    (forall a b : nat,
      gram_from_Phi N inv_N Phi a b =
      inv_N * sumN N (fun k : nat => Phi a k * Phi b k)) ->
    (forall k : nat, (k < N)%nat ->
      sumN S_cnt (fun j : nat => Phi j k * c j) = scale * w k) ->
    inv_N * scale = inv_sqrtN ->
    forall i : nat, (i < S_cnt)%nat ->
      inv_sqrtN * sumN N (fun k : nat => w k * Phi i k)
      = sumN S_cnt (fun j : nat =>
          gram_from_Phi N inv_N Phi i j * c j).
Proof.
  intros N S_cnt inv_N scale inv_sqrtN Phi w c Hgram Hspan Hscale i Hi.
  assert (Hrhs0 :
    sumN S_cnt (fun j : nat => gram_from_Phi N inv_N Phi i j * c j)
    = sumN S_cnt (fun j : nat =>
        (inv_N * sumN N (fun k : nat => Phi i k * Phi j k)) * c j)).
  { apply sumN_ext. intros j Hj. rewrite (Hgram i j). reflexivity. }
  rewrite Hrhs0.
  assert (Hrhs1 :
    sumN S_cnt (fun j : nat =>
      (inv_N * sumN N (fun k : nat => Phi i k * Phi j k)) * c j)
    = sumN S_cnt (fun j : nat =>
      inv_N * (sumN N (fun k : nat => Phi i k * Phi j k) * c j))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hrhs1.
  rewrite (sumN_scale_l S_cnt inv_N
    (fun j : nat => sumN N (fun k : nat => Phi i k * Phi j k) * c j)).
  assert (Hrhs2 :
    sumN S_cnt (fun j : nat =>
      sumN N (fun k : nat => Phi i k * Phi j k) * c j)
    = sumN S_cnt (fun j : nat =>
      sumN N (fun k : nat => (Phi i k * Phi j k) * c j))).
  { apply sumN_ext. intros j Hj.
    symmetry.
    apply sumN_scale_r. }
  rewrite Hrhs2.
  rewrite sumN_comm.
  assert (Hfactor :
    sumN N (fun k : nat =>
      sumN S_cnt (fun j : nat => (Phi i k * Phi j k) * c j))
    = sumN N (fun k : nat =>
      Phi i k * sumN S_cnt (fun j : nat => Phi j k * c j))).
  { apply sumN_ext. intros k Hk.
    transitivity (sumN S_cnt (fun j : nat =>
      Phi i k * (Phi j k * c j))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite Hfactor.
  assert (Hspan_sum :
    sumN N (fun k : nat =>
      Phi i k * sumN S_cnt (fun j : nat => Phi j k * c j))
    = sumN N (fun k : nat => Phi i k * (scale * w k))).
  { apply sumN_ext. intros k Hk.
    rewrite (Hspan k Hk). reflexivity. }
  rewrite Hspan_sum.
  assert (Hscale_sum :
    sumN N (fun k : nat => Phi i k * (scale * w k))
    = scale * sumN N (fun k : nat => w k * Phi i k)).
  { transitivity (sumN N (fun k : nat => scale * (w k * Phi i k))).
    - apply sumN_ext. intros k Hk. ring.
    - apply sumN_scale_l. }
  rewrite Hscale_sum.
  replace (inv_N * (scale * sumN N (fun k : nat => w k * Phi i k)))
    with ((inv_N * scale) * sumN N (fun k : nat => w k * Phi i k))
    by ring.
  rewrite Hscale.
  reflexivity.
Qed.
