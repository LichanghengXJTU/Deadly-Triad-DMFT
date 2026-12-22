From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0121_ngq_step07_kernel_span_projection :
  forall (N Bdim : nat) (invN invS : R) (Phi : Mat) (c : Vec),
    invN = invS * invS ->
    (forall i j : nat, (i < N)%nat -> (j < N)%nat ->
      gram_from_Phi N invN Phi i j =
      invN * sumN Bdim (fun a => Phi i a * Phi j a)) ->
    forall i : nat, (i < N)%nat ->
      invS * sumN Bdim
        (fun a => Phi i a * (invS * sumN N (fun j => Phi j a * c j)))
      = sumN N (fun j => gram_from_Phi N invN Phi i j * c j).
Proof.
  intros N Bdim invN invS Phi c Hinv Hgram i Hi.
  assert (H1 :
    sumN Bdim
      (fun a => Phi i a * (invS * sumN N (fun j => Phi j a * c j)))
    = invS * sumN Bdim
      (fun a => Phi i a * sumN N (fun j => Phi j a * c j))).
  { transitivity
      (sumN Bdim
        (fun a => invS * (Phi i a * sumN N (fun j => Phi j a * c j)))).
    - apply sumN_ext. intros a Ha. ring.
    - rewrite sumN_scale_l. reflexivity. }
  rewrite H1.
  replace
    (invS * (invS * sumN Bdim
      (fun a => Phi i a * sumN N (fun j => Phi j a * c j))))
    with
    (invS * invS * sumN Bdim
      (fun a => Phi i a * sumN N (fun j => Phi j a * c j)))
    by ring.
  assert (Hdist :
    sumN Bdim
      (fun a => Phi i a * sumN N (fun j => Phi j a * c j))
    = sumN Bdim
      (fun a => sumN N (fun j => Phi i a * (Phi j a * c j)))).
  { apply sumN_ext. intros a Ha.
    symmetry. apply sumN_scale_l. }
  rewrite Hdist.
  rewrite (sumN_comm Bdim N
    (fun a j : nat => Phi i a * (Phi j a * c j))).
  assert (Hinner :
    forall j : nat, (j < N)%nat ->
      sumN Bdim (fun a => Phi i a * (Phi j a * c j))
      = (sumN Bdim (fun a => Phi i a * Phi j a)) * c j).
  { intros j Hj.
    transitivity
      (sumN Bdim (fun a => (Phi i a * Phi j a) * c j)).
    - apply sumN_ext. intros a Ha. ring.
    - apply sumN_scale_r. }
  assert (Hswap :
    sumN N (fun j =>
      sumN Bdim (fun a => Phi i a * (Phi j a * c j)))
    = sumN N (fun j =>
      (sumN Bdim (fun a => Phi i a * Phi j a)) * c j)).
  { apply sumN_ext. intros j Hj. apply Hinner. exact Hj. }
  rewrite Hswap.
  rewrite <- Hinv.
  transitivity
    (sumN N (fun j =>
      invN * ((sumN Bdim (fun a => Phi i a * Phi j a)) * c j))).
  { symmetry. apply sumN_scale_l. }
  apply sumN_ext. intros j Hj.
  assert (Hg :
    gram_from_Phi N invN Phi i j =
    invN * sumN Bdim (fun a => Phi i a * Phi j a)).
  { apply Hgram; [exact Hi | exact Hj]. }
  rewrite Hg. ring.
Qed.
