From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0140_step04_gaussian_bilinear_expansion :
  forall (N L : nat) (J : nat -> Vec) (K : nat -> nat -> R),
    (- (1 / 2)) *
      sumN L (fun n =>
        sumN L (fun m => K n m * dot N (J n) (J m)))
    =
    (- (1 / 2)) *
      sumN L (fun n =>
        sumN L (fun m =>
          sumN N (fun i => K n m * (J n i * J m i)))).
Proof.
  intros N L J K.
  assert (Hquad :
    sumN L (fun n =>
      sumN L (fun m => K n m * dot N (J n) (J m)))
    =
    sumN L (fun n =>
      sumN L (fun m =>
        sumN N (fun i => K n m * (J n i * J m i))))).
  { apply sumN_ext. intros n Hn.
    apply sumN_ext. intros m Hm.
    unfold dot.
    rewrite <- (sumN_scale_l N (K n m)
      (fun i => J n i * J m i)).
    reflexivity. }
  rewrite Hquad.
  reflexivity.
Qed.
