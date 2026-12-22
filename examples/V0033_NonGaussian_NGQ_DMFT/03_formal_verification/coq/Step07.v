From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_inner_scalar_combine :
  forall (s a c p : R),
    s * (a * (s * (c * p))) = ((s * s) * c) * (a * p).
Proof.
  intros s a c p.
  ring.
Qed.

Lemma Step07_scalar_pair_swap :
  forall (x A c : R),
    (x * c) * A = (x * A) * c.
Proof.
  intros x A c.
  ring.
Qed.

Lemma Step07_kernel_projection_single :
  forall (N B : nat) (inv_s : R) (Phi : Mat) (v : Vec) (c : nat -> R),
    (forall j, (j < N)%nat -> v j = inv_s * sumN B (fun b => c b * Phi b j)) ->
    forall a : nat,
      inv_s * dot N (fun j => Phi a j) v =
      sumN B (fun b => gram_from_Phi N (inv_s * inv_s) Phi a b * c b).
Proof.
  intros N B inv_s Phi v c Hv a.
  unfold dot, gram_from_Phi.
  assert (Hvsum :
    sumN N (fun j => Phi a j * v j) =
    sumN N (fun j => Phi a j * (inv_s * sumN B (fun b => c b * Phi b j)))).
  { apply sumN_ext. intros j Hj. rewrite (Hv j Hj). reflexivity. }
  rewrite Hvsum.
  rewrite <- (sumN_scale_l N inv_s (fun j => Phi a j * (inv_s * sumN B (fun b => c b * Phi b j)))).
  transitivity
    (sumN N (fun j => sumN B (fun b => inv_s * (Phi a j * (inv_s * (c b * Phi b j)))))).
  - apply sumN_ext. intros j Hj.
    rewrite <- (sumN_scale_l B inv_s (fun b => c b * Phi b j)).
    rewrite <- (sumN_scale_l B (Phi a j) (fun b => inv_s * (c b * Phi b j))).
    rewrite <- (sumN_scale_l B inv_s (fun b => Phi a j * (inv_s * (c b * Phi b j)))).
    reflexivity.
  - rewrite (sumN_comm N B (fun j b => inv_s * (Phi a j * (inv_s * (c b * Phi b j))))).
    apply sumN_ext. intros b Hb.
    transitivity
      (sumN N (fun j => ((inv_s * inv_s) * c b) * (Phi a j * Phi b j))).
    + apply sumN_ext. intros j Hj.
      apply Step07_inner_scalar_combine with (s := inv_s) (a := Phi a j) (c := c b) (p := Phi b j).
    + rewrite (sumN_scale_l N ((inv_s * inv_s) * c b) (fun j => Phi a j * Phi b j)).
      apply (Step07_scalar_pair_swap (inv_s * inv_s) (sumN N (fun j => Phi a j * Phi b j)) (c b)).
Qed.

Theorem v0033_ngq_step07_kernel_span_projection :
  forall (N M B : nat) (inv_sN inv_sM : R)
         (Phi Psi : Mat) (w vth : Vec) (cw cpi : nat -> R),
    (forall j, (j < N)%nat -> w j = inv_sN * sumN B (fun b => cw b * Phi b j)) ->
    (forall j, (j < M)%nat -> vth j = inv_sM * sumN B (fun b => cpi b * Psi b j)) ->
    (forall a : nat,
      inv_sN * dot N (fun j => Phi a j) w =
      sumN B (fun b => gram_from_Phi N (inv_sN * inv_sN) Phi a b * cw b))
    /\
    (forall a : nat,
      inv_sM * dot M (fun j => Psi a j) vth =
      sumN B (fun b => gram_from_Phi M (inv_sM * inv_sM) Psi a b * cpi b)).
Proof.
  intros N M B inv_sN inv_sM Phi Psi w vth cw cpi Hw Hv.
  repeat match goal with |- _ /\ _ => split end.
  - intros a. exact (Step07_kernel_projection_single N B inv_sN Phi w cw Hw a).
  - intros a. exact (Step07_kernel_projection_single M B inv_sM Psi vth cpi Hv a).
Qed.
