From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0116_ngq_step07_kernel_span_projection :
  forall (B N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (b : nat),
    (b < B)%nat ->
    inv_sN *
      sumN N
        (fun j => Phi b j *
          (inv_sN * sumN B (fun b' => Phi b' j * c b')))
    =
    sumN B
      (fun b' => gram_from_Phi N (inv_sN * inv_sN) Phi b b' * c b').
Proof.
  intros B N inv_sN Phi c b Hb.
  unfold gram_from_Phi.
  assert (H1 :
    inv_sN *
      sumN N
        (fun j => Phi b j *
          (inv_sN * sumN B (fun b' => Phi b' j * c b')))
    =
    inv_sN *
      sumN N
        (fun j => inv_sN *
          sumN B (fun b' => Phi b j * (Phi b' j * c b')))).
  { apply (f_equal (fun x : R => inv_sN * x)).
    apply sumN_ext.
    intros j Hj.
    rewrite (sumN_scale_l B (Phi b j) (fun b' => Phi b' j * c b')).
    ring. }
  assert (H2 :
    inv_sN *
      sumN N
        (fun j => inv_sN *
          sumN B (fun b' => Phi b j * (Phi b' j * c b')))
    =
    inv_sN * inv_sN *
      sumN N
        (fun j =>
          sumN B (fun b' => Phi b j * (Phi b' j * c b')))).
  { rewrite (sumN_scale_l N inv_sN
      (fun j => sumN B (fun b' => Phi b j * (Phi b' j * c b')))).
    ring. }
  assert (H3 :
    sumN N
      (fun j =>
        sumN B (fun b' => Phi b j * (Phi b' j * c b')))
    =
    sumN B
      (fun b' =>
        sumN N (fun j => Phi b j * (Phi b' j * c b')))).
  { apply sumN_comm. }
  assert (H4 :
    forall b',
      sumN N (fun j => Phi b j * (Phi b' j * c b'))
      =
      sumN N (fun j => Phi b j * Phi b' j) * c b').
  { intro b'.
    rewrite <- (sumN_scale_r N (c b') (fun j => Phi b j * Phi b' j)).
    apply sumN_ext.
    intros j Hj.
    ring. }
  rewrite H1, H2, H3.
  rewrite <- (sumN_scale_l B (inv_sN * inv_sN)
    (fun b' => sumN N (fun j => Phi b j * (Phi b' j * c b')))).
  apply sumN_ext.
  intros b' Hb'.
  rewrite (H4 b').
  ring.
Qed.
