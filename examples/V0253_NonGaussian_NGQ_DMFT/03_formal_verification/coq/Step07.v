From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0253_ngq_step07_kernel_span_projection :
  forall (N D : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    sumN N (fun s =>
      (inv_sN * Phi i s) *
      (inv_sN * sumN D (fun j => Phi j s * c j)))
    =
    sumN D (fun j =>
      gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j).
Proof.
  intros N D inv_sN Phi c i.
  assert (H1 :
    sumN N (fun s =>
      (inv_sN * Phi i s) *
      (inv_sN * sumN D (fun j => Phi j s * c j)))
    =
    sumN N (fun s =>
      (inv_sN * inv_sN) *
      (Phi i s * sumN D (fun j => Phi j s * c j)))).
  { apply sumN_ext.
    intros s Hs.
    ring. }
  rewrite H1.
  assert (H2 :
    sumN N (fun s =>
      (inv_sN * inv_sN) *
      (Phi i s * sumN D (fun j => Phi j s * c j)))
    =
    sumN N (fun s =>
      (inv_sN * inv_sN) *
      sumN D (fun j => Phi i s * (Phi j s * c j)))).
  { apply sumN_ext.
    intros s Hs.
    rewrite <- (sumN_scale_l D (Phi i s) (fun j => Phi j s * c j)).
    ring. }
  rewrite H2.
  rewrite sumN_scale_l.
  rewrite (sumN_comm N D (fun s j => Phi i s * (Phi j s * c j))).
  rewrite <- (sumN_scale_l D (inv_sN * inv_sN)
              (fun j => sumN N (fun s => Phi i s * (Phi j s * c j)))).
  apply sumN_ext.
  intros j Hj.
  unfold gram_from_Phi.
  assert (Hinner :
    sumN N (fun s => Phi i s * (Phi j s * c j))
    =
    sumN N (fun s => Phi i s * Phi j s) * c j).
  { rewrite <- (sumN_scale_r N (c j) (fun s => Phi i s * Phi j s)).
    apply sumN_ext.
    intros s Hs.
    ring. }
  rewrite Hinner.
  ring.
Qed.
