From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_kernel_projection
    (N : nat) (inv_sN : R) (Phi : Mat) (B : nat) (c : Vec) : Vec :=
  fun b => sumN B (fun j => gram_from_Phi N inv_sN Phi b j * c j).

Theorem v0177_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : Vec),
    sumN B (fun b => c b * step07_kernel_projection N inv_sN Phi B c b)
    =
    sumN B (fun j =>
      sumN B (fun i => c i * gram_from_Phi N inv_sN Phi i j * c j)).
Proof.
  intros N B inv_sN Phi c.
  unfold step07_kernel_projection.
  assert (H1 :
    sumN B (fun b => c b * sumN B (fun j => gram_from_Phi N inv_sN Phi b j * c j))
    =
    sumN B (fun b =>
      sumN B (fun j => c b * (gram_from_Phi N inv_sN Phi b j * c j)))).
  { apply sumN_ext. intros b Hb.
    symmetry.
    apply sumN_scale_l. }
  rewrite H1.
  rewrite (sumN_comm B B
    (fun b j => c b * (gram_from_Phi N inv_sN Phi b j * c j))).
  apply sumN_ext. intros j Hj.
  apply sumN_ext. intros i Hi.
  ring.
Qed.
