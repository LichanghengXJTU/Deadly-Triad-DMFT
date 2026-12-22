From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0058_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (a : nat),
    sumN N (fun j => (inv_sN * Phi a j) *
      (inv_sN * sumN B (fun b => Phi b j * c b)))
    = sumN B (fun b =>
        (gram_from_Phi N (inv_sN * inv_sN) Phi) a b * c b).
Proof.
  intros N B inv_sN Phi c a.
  assert (H1 :
    sumN N (fun j => (inv_sN * Phi a j) *
      (inv_sN * sumN B (fun b => Phi b j * c b)))
    = sumN N (fun j => (inv_sN * inv_sN) *
      (Phi a j * sumN B (fun b => Phi b j * c b)))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite H1.
  rewrite (sumN_scale_l N (inv_sN * inv_sN)
    (fun j => Phi a j * sumN B (fun b => Phi b j * c b))).
  assert (H2 :
    sumN N (fun j => Phi a j * sumN B (fun b => Phi b j * c b))
    = sumN N (fun j =>
        sumN B (fun b => Phi a j * (Phi b j * c b)))).
  { apply sumN_ext. intros j Hj.
    rewrite <- (sumN_scale_l B (Phi a j)
      (fun b => Phi b j * c b)).
    reflexivity. }
  rewrite H2.
  rewrite (sumN_comm N B
    (fun j b => Phi a j * (Phi b j * c b))).
  rewrite <- (sumN_scale_l B (inv_sN * inv_sN)
    (fun b => sumN N (fun j => Phi a j * (Phi b j * c b)))).
  unfold gram_from_Phi.
  apply sumN_ext.
  intros b Hb.
  assert (H3 :
    sumN N (fun j => Phi a j * (Phi b j * c b))
    = sumN N (fun j => Phi a j * Phi b j) * c b).
  { rewrite <- (sumN_scale_r N (c b)
      (fun j => Phi a j * Phi b j)).
    apply sumN_ext. intros j Hj. ring. }
  rewrite H3.
  ring.
Qed.
