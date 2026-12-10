From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0031_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((1 / (Hdd * Htt - Hdt ^ 2)) *
       (Htt * uD * uD + (- Hdt) * uD * utau +
        (- Hdt) * utau * uD + Hdd * utau * utau)
     =
     (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
       (Hdd * Htt - Hdt ^ 2)) /\
    (forall (N : nat) (Xnext Xnow Bdrift Zeta Xhat : Vec),
       dot N Xhat (fun j => Xnext j - Xnow j)
       - dot N Xhat Bdrift
       - dot N Xhat Zeta
       =
       dot N Xhat (fun j => Xnext j - (Xnow j + Bdrift j + Zeta j))).
Proof.
  intros Hdd Hdt Htt uD utau Hdet.
  split.
  - field; exact Hdet.
  - intros N Xnext Xnow Bdrift Zeta Xhat.
    unfold dot.
    rewrite <- (sumN_minus N
      (fun j => Xhat j * (Xnext j - Xnow j))
      (fun j => Xhat j * Bdrift j)).
    rewrite <- (sumN_minus N
      (fun j => Xhat j * (Xnext j - Xnow j) - Xhat j * Bdrift j)
      (fun j => Xhat j * Zeta j)).
    apply sumN_ext.
    intros j Hj.
    ring.
Qed.
