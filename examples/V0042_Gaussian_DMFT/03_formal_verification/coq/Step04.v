From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_half : R := 1 / 2.

Definition Step04_Kstar (x : Vec) (delta : Mat) : nat -> nat -> R :=
  fun i j => 1 + x i * x j + delta i j.

Definition Step04_bilinear_compact
    (N : nat) (x : Vec) (delta : Mat) (J : Vec) : R :=
  - Step04_half *
    sumN N (fun i =>
      J i * sumN N (fun j => Step04_Kstar x delta i j * J j)).

Definition Step04_bilinear_expanded
    (N : nat) (x : Vec) (delta : Mat) (J : Vec) : R :=
  sumN N (fun i =>
    sumN N (fun j =>
      - Step04_half * (J i * (Step04_Kstar x delta i j * J j)))).

Definition Step04_source_quad
    (N : nat) (Kmat : Mat) (Jvec : Vec) : R :=
  dot N (fun i => sumN N (fun j => Kmat i j * Jvec j)) Jvec.

Theorem v0042_step04_gaussian_bilinear_expansion :
  forall (N : nat) (x J : Vec) (delta Kmat : Mat) (Jvec : Vec) (g Jcurr : R),
    (Step04_source_quad N Kmat Jvec <> 0 ->
       - Step04_half * (g ^ 2 / Step04_source_quad N Kmat Jvec) - Jcurr * g
       =
       - Step04_half *
           ((g + Step04_source_quad N Kmat Jvec * Jcurr) ^ 2 /
             Step04_source_quad N Kmat Jvec)
         + Step04_half * (Step04_source_quad N Kmat Jvec * Jcurr ^ 2))
    /\ (exp (- Step04_half * Step04_source_quad N Kmat Jvec) *
          exp (Step04_half * Step04_source_quad N Kmat Jvec) = 1)
    /\ (Step04_bilinear_compact N x delta J =
          Step04_bilinear_expanded N x delta J).
Proof.
  intros N x J delta Kmat Jvec g Jcurr.
  repeat split.
  - intros HQ.
    set (Q := Step04_source_quad N Kmat Jvec).
    assert (HQ0 : Q <> 0) by (unfold Q; exact HQ).
    unfold Step04_half.
    field; repeat split; try assumption; try lra; try nra; try ring.
  - set (Q := Step04_source_quad N Kmat Jvec).
    rewrite <- exp_plus.
    replace (- Step04_half * Q + Step04_half * Q) with 0 by ring.
    apply exp_0.
  - unfold Step04_bilinear_compact, Step04_bilinear_expanded.
    symmetry.
    rewrite <- (sumN_scale_l N (- Step04_half)
      (fun i => J i * sumN N (fun j => Step04_Kstar x delta i j * J j))).
    apply sumN_ext.
    intros i Hi.
    transitivity
      (sumN N (fun j =>
        (- Step04_half * J i) * (Step04_Kstar x delta i j * J j))).
    + apply sumN_ext.
      intros j Hj.
      ring.
    + rewrite sumN_scale_l.
      ring.
Qed.
