From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0099_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c w : Vec),
    (forall k, (k < N)%nat ->
       inv_sN * sumN S_cnt (fun j => Phi j k * c j) = w k) ->
    forall i, (i < S_cnt)%nat ->
      sumN S_cnt
        (fun j => gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j)
      = inv_sN * sumN N (fun k => Phi i k * w k).
Proof.
  intros N S_cnt inv_sN Phi c w Hw i Hi.
  unfold gram_from_Phi.
  cbn beta.

  assert (H1 :
    sumN S_cnt
      (fun j =>
        (inv_sN * inv_sN * sumN N (fun k => Phi i k * Phi j k)) * c j)
    = (inv_sN * inv_sN) *
      sumN S_cnt
        (fun j => (sumN N (fun k => Phi i k * Phi j k)) * c j)).
  { rewrite <- sumN_scale_l.
    apply sumN_ext; intros j Hj.
    ring. }
  rewrite H1; clear H1.

  assert (Hinner :
    sumN S_cnt
      (fun j => (sumN N (fun k => Phi i k * Phi j k)) * c j)
    = sumN S_cnt
      (fun j => sumN N (fun k => (Phi i k * Phi j k) * c j))).
  { apply sumN_ext; intros j Hj.
    symmetry.
    apply sumN_scale_r. }
  rewrite Hinner; clear Hinner.

  rewrite sumN_comm.

  assert (H2 : forall k, (k < N)%nat ->
    sumN S_cnt (fun j => (Phi i k * Phi j k) * c j)
    = Phi i k * sumN S_cnt (fun j => Phi j k * c j)).
  { intros k Hk.
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros j Hj.
    ring. }

  assert (Hsum2 :
    sumN N (fun k => sumN S_cnt (fun j => (Phi i k * Phi j k) * c j))
    = sumN N
        (fun k => Phi i k * sumN S_cnt (fun j => Phi j k * c j))).
  { apply sumN_ext; intros k Hk.
    apply H2.
    exact Hk. }
  rewrite Hsum2; clear Hsum2.

  assert (Hwsum :
    sumN N (fun k => Phi i k * w k)
    = inv_sN *
      sumN N
        (fun k => Phi i k * sumN S_cnt (fun j => Phi j k * c j))).
  { rewrite <- sumN_scale_l.
    apply sumN_ext; intros k Hk.
    specialize (Hw k Hk).
    rewrite <- Hw.
    ring. }
  rewrite Hwsum.
  ring.
Qed.
