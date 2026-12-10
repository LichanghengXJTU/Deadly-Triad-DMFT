From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition V0030Mat : Type := nat -> nat -> R.

Definition V0030_cov_lhs (N : nat) (x y : V0030Mat) (i j : nat) : R :=
  sumN N (fun k : nat => (x i k + y i k) * (x j k + y j k)).

Definition V0030_cov_rhs (N : nat) (x y : V0030Mat) (i j : nat) : R :=
  sumN N (fun k : nat => x i k * x j k)
  + sumN N (fun k : nat => x i k * y j k)
  + sumN N (fun k : nat => y i k * x j k)
  + sumN N (fun k : nat => y i k * y j k).

Lemma v0030_ngq_step10_frechet_mean_evolution :
  forall (alpha : R) (z dz1 dz2 : Vec) (i : nat),
    alpha * (z i + dz1 i) + (1 - alpha) * (z i + dz2 i)
    = z i + alpha * dz1 i + (1 - alpha) * dz2 i.
Proof.
  intros alpha z dz1 dz2 i.
  ring.
Qed.

Theorem v0030_ngq_step10_frechet_covariance_evolution :
  forall (N : nat) (x y : V0030Mat) (i j : nat),
    V0030_cov_lhs N x y i j = V0030_cov_rhs N x y i j.
Proof.
  intros N x y i j.
  unfold V0030_cov_lhs, V0030_cov_rhs.
  assert (Hpoint :
    forall k : nat,
      (x i k + y i k) * (x j k + y j k)
      = x i k * x j k + x i k * y j k + y i k * x j k + y i k * y j k).
  { intro k. ring. }
  rewrite (sumN_ext N
    (fun k : nat => (x i k + y i k) * (x j k + y j k))
    (fun k : nat => x i k * x j k + x i k * y j k + y i k * x j k + y i k * y j k)
    (fun k Hk => Hpoint k)).
  repeat rewrite sumN_plus.
  ring.
Qed.
