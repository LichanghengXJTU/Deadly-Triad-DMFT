From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0236_step04_gaussian_bilinear_expansion :
  forall (Kvar Jcurr g : R) (Kmat : Mat) (Jvec : Vec),
    Kvar <> 0 ->
    (forall i j, Kmat i j = Kmat j i) ->
    (exp (- g ^ 2 / (2 * Kvar) - Jcurr * g) =
      exp (- (g + Kvar * Jcurr) ^ 2 / (2 * Kvar)) *
      exp ((1 / 2) * Kvar * Jcurr ^ 2)) /\
    (- (1 / 2) *
      sumN 4%nat (fun i => Jvec i * sumN 4%nat (fun j => Kmat i j * Jvec j)) =
     - (1 / 2) *
       (Kmat 0%nat 0%nat * Jvec 0%nat ^ 2 +
        Kmat 1%nat 1%nat * Jvec 1%nat ^ 2 +
        Kmat 2%nat 2%nat * Jvec 2%nat ^ 2 +
        Kmat 3%nat 3%nat * Jvec 3%nat ^ 2 +
        2 * Kmat 0%nat 1%nat * Jvec 0%nat * Jvec 1%nat +
        2 * Kmat 0%nat 2%nat * Jvec 0%nat * Jvec 2%nat +
        2 * Kmat 0%nat 3%nat * Jvec 0%nat * Jvec 3%nat +
        2 * Kmat 1%nat 2%nat * Jvec 1%nat * Jvec 2%nat +
        2 * Kmat 1%nat 3%nat * Jvec 1%nat * Jvec 3%nat +
        2 * Kmat 2%nat 3%nat * Jvec 2%nat * Jvec 3%nat)).
Proof.
  intros Kvar Jcurr g Kmat Jvec HK Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - assert (H2 : 2 <> 0) by lra.
    assert (H2K : 2 * Kvar <> 0).
    { intros Hprod. apply HK. lra. }
    rewrite <- exp_plus.
    f_equal.
    field; repeat split; try assumption; try lra; try nra.
  - apply (f_equal (fun x => - (1 / 2) * x)).
    simpl.
    rewrite (Hsym 1%nat 0%nat).
    rewrite (Hsym 2%nat 0%nat).
    rewrite (Hsym 2%nat 1%nat).
    rewrite (Hsym 3%nat 0%nat).
    rewrite (Hsym 3%nat 1%nat).
    rewrite (Hsym 3%nat 2%nat).
    ring.
Qed.
