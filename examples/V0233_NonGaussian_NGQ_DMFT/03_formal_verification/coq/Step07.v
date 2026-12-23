From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0233_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (w c V : Vec),
    (forall j, (j < N)%nat ->
       w j = inv_sN * sumN S_cnt (fun t => Phi t j * c t)) ->
    (forall s, (s < S_cnt)%nat ->
       V s = inv_sN * sumN N (fun j => w j * Phi s j)) ->
    forall s, (s < S_cnt)%nat ->
      V s = sumN S_cnt
              (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S_cnt inv_sN Phi w c V Hw HV s Hs.
  rewrite (HV s Hs).

  assert (Hwsum :
    sumN N (fun j => w j * Phi s j) =
    sumN N (fun j =>
      (inv_sN * sumN S_cnt (fun t => Phi t j * c t)) * Phi s j)).
  { apply sumN_ext; intros j Hj.
    rewrite (Hw j Hj).
    reflexivity. }
  rewrite Hwsum.

  assert (Hpush :
    sumN N (fun j =>
      (inv_sN * sumN S_cnt (fun t => Phi t j * c t)) * Phi s j) =
    sumN N (fun j =>
      sumN S_cnt (fun t => inv_sN * (Phi t j * c t) * Phi s j))).
  { apply sumN_ext; intros j Hj.
    rewrite sumN_scale_r.
    rewrite sumN_scale_l.
    reflexivity. }
  rewrite Hpush.

  rewrite (sumN_comm N S_cnt
    (fun j t => inv_sN * (Phi t j * c t) * Phi s j)).

  rewrite <- (sumN_scale_l S_cnt inv_sN
    (fun t => sumN N
      (fun j => inv_sN * (Phi t j * c t) * Phi s j))).

  apply sumN_ext; intros t Ht.
  unfold gram_from_Phi.

  assert (Hinner :
    sumN N (fun j => inv_sN * (Phi t j * c t) * Phi s j) =
    (inv_sN * c t) * sumN N (fun j => Phi s j * Phi t j)).
  { rewrite <- (sumN_scale_l N (inv_sN * c t)
      (fun j => Phi s j * Phi t j)).
    apply sumN_ext; intros j Hj.
    ring. }

  rewrite Hinner.
  ring.
Qed.
