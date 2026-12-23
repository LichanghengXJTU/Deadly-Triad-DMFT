From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0168_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : nat -> R) (k : nat),
    inv_sN * dot N (fun j => Phi k j)
      (fun j => inv_sN * sumN B (fun b => c b * Phi b j))
    = sumN B (fun b => gram_from_Phi N (inv_sN * inv_sN) Phi k b * c b).
Proof.
  intros N B inv_sN Phi c k.
  unfold gram_from_Phi, dot.
  assert (Hcomm :
    sumN N (fun j => sumN B (fun b => Phi k j * (c b * Phi b j)))
    = sumN B (fun b => sumN N (fun j => Phi k j * (c b * Phi b j)))).
  { exact (sumN_comm N B (fun j b => Phi k j * (c b * Phi b j))). }
  assert (H_L1 :
    inv_sN * sumN N (fun j => Phi k j * (inv_sN * sumN B (fun b => c b * Phi b j)))
    = inv_sN * sumN N (fun j => inv_sN * sumN B (fun b => Phi k j * (c b * Phi b j)))).
  { f_equal.
    apply sumN_ext. intros j Hj.
    replace (Phi k j * (inv_sN * sumN B (fun b => c b * Phi b j)))
      with (inv_sN * (Phi k j * sumN B (fun b => c b * Phi b j))) by ring.
    rewrite <- (sumN_scale_l B (Phi k j) (fun b => c b * Phi b j)).
    reflexivity. }
  rewrite H_L1.
  rewrite (sumN_scale_l N inv_sN
    (fun j => sumN B (fun b => Phi k j * (c b * Phi b j)))).
  replace (inv_sN * (inv_sN *
    sumN N (fun j => sumN B (fun b => Phi k j * (c b * Phi b j)))))
    with ((inv_sN * inv_sN) *
      sumN N (fun j => sumN B (fun b => Phi k j * (c b * Phi b j)))) by ring.
  rewrite Hcomm.
  rewrite <- (sumN_scale_l B (inv_sN * inv_sN)
    (fun b => sumN N (fun j => Phi k j * (c b * Phi b j)))).
  apply sumN_ext. intros b Hb.
  replace (sumN N (fun j => Phi k j * (c b * Phi b j)))
    with (sumN N (fun j => (Phi k j * Phi b j) * c b)).
  2: { apply sumN_ext. intros j Hj. ring. }
  rewrite (sumN_scale_r N (c b) (fun j => Phi k j * Phi b j)).
  ring.
Qed.
