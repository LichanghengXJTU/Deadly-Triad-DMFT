From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0025_ngq_step10_frechet_covariance_evolution :
  forall (N : nat) (Z D : nat -> nat -> R) (i j : nat),
    sumN N (fun k => (Z i k + D i k) * (Z j k + D j k)) =
    sumN N (fun k => Z i k * Z j k) +
    sumN N (fun k => Z i k * D j k) +
    sumN N (fun k => D i k * Z j k) +
    sumN N (fun k => D i k * D j k).
Proof.
  intros N Z D i j.
  assert (H :
    sumN N (fun k => (Z i k + D i k) * (Z j k + D j k)) =
    sumN N (fun k => Z i k * Z j k + Z i k * D j k
                    + D i k * Z j k + D i k * D j k)).
  { apply sumN_ext.
    intros k Hk.
    ring. }
  rewrite H.
  clear H.
  repeat rewrite sumN_plus.
  ring.
Qed.
