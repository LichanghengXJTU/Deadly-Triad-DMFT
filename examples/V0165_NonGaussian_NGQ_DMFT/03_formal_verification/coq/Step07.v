From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import
  Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction
  Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0165_ngq_step07_kernel_span_projection :
  forall (N B : nat) (Phi : Mat) (c : nat -> R) (inv_sN : R) (b : nat),
    (b < B)%nat ->
    inv_sN * sumN N
      (fun j => Phi j b *
        (inv_sN * sumN B (fun b' => c b' * Phi j b')))
    =
    sumN B
      (fun b' => gram_from_Phi N (inv_sN * inv_sN) (fun i j => Phi j i) b b' * c b').
Proof.
  intros N B Phi c inv_sN b Hb.
  clear Hb.
  assert (Hfac :
    inv_sN * sumN N
      (fun j => Phi j b *
        (inv_sN * sumN B (fun b' => c b' * Phi j b')))
    = (inv_sN * inv_sN) * sumN N
        (fun j => Phi j b * sumN B (fun b' => c b' * Phi j b'))).
  {
    transitivity (inv_sN * (inv_sN * sumN N
      (fun j => Phi j b * sumN B (fun b' => c b' * Phi j b')))).
    - apply (f_equal (fun x => inv_sN * x)).
      rewrite <- (sumN_scale_l N inv_sN
        (fun j => Phi j b * sumN B (fun b' => c b' * Phi j b'))).
      apply sumN_ext; intros j Hj; ring.
    - ring.
  }
  assert (Hcore :
    sumN N (fun j => Phi j b * sumN B (fun b' => c b' * Phi j b'))
    = sumN B (fun b' => c b' * sumN N (fun j => Phi j b * Phi j b'))).
  {
    transitivity (sumN N (fun j => sumN B (fun b' => Phi j b * (c b' * Phi j b')))).
    - apply sumN_ext; intros j Hj.
      rewrite <- (sumN_scale_l B (Phi j b) (fun b' => c b' * Phi j b')).
      reflexivity.
    - rewrite (sumN_comm N B (fun j b' => Phi j b * (c b' * Phi j b'))).
      apply sumN_ext; intros b' Hb'.
      transitivity (sumN N (fun j => c b' * (Phi j b * Phi j b'))).
      + apply sumN_ext; intros j Hj; ring.
      + rewrite (sumN_scale_l N (c b') (fun j => Phi j b * Phi j b')).
        reflexivity.
  }
  assert (Hmid :
    (inv_sN * inv_sN) * sumN N
      (fun j => Phi j b * sumN B (fun b' => c b' * Phi j b'))
    = sumN B
        (fun b' => ((inv_sN * inv_sN) * sumN N
          (fun j => Phi j b * Phi j b')) * c b')).
  {
    rewrite Hcore.
    rewrite <- (sumN_scale_l B (inv_sN * inv_sN)
      (fun b' => c b' * sumN N (fun j => Phi j b * Phi j b'))).
    apply sumN_ext; intros b' Hb'; ring.
  }
  assert (Hgram : forall a b',
    gram_from_Phi N (inv_sN * inv_sN) (fun i j => Phi j i) a b'
    = sumN N (fun j => (inv_sN * inv_sN) * (Phi j a * Phi j b'))).
  {
    intros a b'.
    unfold gram_from_Phi.
    try rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun j => Phi j a * Phi j b')).
    reflexivity.
  }
  transitivity
    (sumN B
       (fun b' => ((inv_sN * inv_sN) * sumN N
         (fun j => Phi j b * Phi j b')) * c b')).
  - rewrite Hfac. rewrite Hmid. reflexivity.
  - apply sumN_ext; intros b' Hb'.
    rewrite Hgram.
    rewrite (sumN_scale_l N (inv_sN * inv_sN)
      (fun j => Phi j b * Phi j b')).
    reflexivity.
Qed.
