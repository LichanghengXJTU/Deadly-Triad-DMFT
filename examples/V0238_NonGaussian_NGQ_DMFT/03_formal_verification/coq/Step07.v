From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0238_ngq_step07_kernel_span_projection :
  forall (S N : nat) (Phi : Mat) (w : Vec) (Kinv : Mat),
    (forall (v : Vec) (s : nat), (s < S)%nat ->
       sumN S (fun u : nat =>
         (sumN S (fun t : nat =>
            gram_from_Phi N (1 / INR N) Phi s t * Kinv t u)) * v u) = v s) ->
    forall (s : nat), (s < S)%nat ->
      sumN S (fun t : nat =>
        gram_from_Phi N (1 / INR N) Phi s t *
        sumN S (fun u : nat =>
          Kinv t u * ((1 / sqrt (INR N)) * sumN N (fun j : nat => Phi u j * w j))))
      = ((1 / sqrt (INR N)) * sumN N (fun j : nat => Phi s j * w j)).
Proof.
  intros S N Phi w Kinv Hinv s Hs.
  set (kphi := gram_from_Phi N (1 / INR N) Phi).
  set (vw := fun u : nat =>
    (1 / sqrt (INR N)) * sumN N (fun j : nat => Phi u j * w j)).
  change (sumN S (fun t : nat =>
            kphi s t * sumN S (fun u : nat => Kinv t u * vw u)) = vw s).
  assert (Hstep :
    sumN S (fun t : nat =>
      kphi s t * sumN S (fun u : nat => Kinv t u * vw u))
    = sumN S (fun u : nat =>
      (sumN S (fun t : nat => kphi s t * Kinv t u)) * vw u)).
  { transitivity
      (sumN S (fun t : nat =>
        sumN S (fun u : nat => kphi s t * (Kinv t u * vw u)))).
    - apply sumN_ext; intros t Ht.
      symmetry.
      apply sumN_scale_l.
    - transitivity
        (sumN S (fun u : nat =>
          sumN S (fun t : nat => kphi s t * (Kinv t u * vw u)))).
      + apply sumN_comm.
      + apply sumN_ext; intros u Hu.
        transitivity
          (sumN S (fun t : nat => (kphi s t * Kinv t u) * vw u)).
        * apply sumN_ext; intros t Ht; ring.
        * apply sumN_scale_r. }
  rewrite Hstep.
  specialize (Hinv vw s Hs).
  unfold kphi.
  exact Hinv.
Qed.
