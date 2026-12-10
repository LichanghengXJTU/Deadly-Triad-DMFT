From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0032_ngq_step10_frechet_covariance_evolution :
  forall (p : R) (z1 z2 dz1 dz2 : nat -> R) (i j : nat),
    p * ((z1 i + dz1 i) - (p * (z1 i + dz1 i) + (1 - p) * (z2 i + dz2 i))) *
        ((z1 j + dz1 j) - (p * (z1 j + dz1 j) + (1 - p) * (z2 j + dz2 j)))
  + (1 - p) * ((z2 i + dz2 i) - (p * (z1 i + dz1 i) + (1 - p) * (z2 i + dz2 i))) *
        ((z2 j + dz2 j) - (p * (z1 j + dz1 j) + (1 - p) * (z2 j + dz2 j)))
  =
    (p * (z1 i - (p * z1 i + (1 - p) * z2 i)) *
         (z1 j - (p * z1 j + (1 - p) * z2 j))
     + (1 - p) * (z2 i - (p * z1 i + (1 - p) * z2 i)) *
         (z2 j - (p * z1 j + (1 - p) * z2 j)))
  + (p * (z1 i - (p * z1 i + (1 - p) * z2 i)) *
         (dz1 j - (p * dz1 j + (1 - p) * dz2 j))
     + (1 - p) * (z2 i - (p * z1 i + (1 - p) * z2 i)) *
         (dz2 j - (p * dz1 j + (1 - p) * dz2 j)))
  + (p * (dz1 i - (p * dz1 i + (1 - p) * dz2 i)) *
         (z1 j - (p * z1 j + (1 - p) * z2 j))
     + (1 - p) * (dz2 i - (p * dz1 i + (1 - p) * dz2 i)) *
         (z2 j - (p * z1 j + (1 - p) * z2 j)))
  + (p * (dz1 i - (p * dz1 i + (1 - p) * dz2 i)) *
         (dz1 j - (p * dz1 j + (1 - p) * dz2 j))
     + (1 - p) * (dz2 i - (p * dz1 i + (1 - p) * dz2 i)) *
         (dz2 j - (p * dz1 j + (1 - p) * dz2 j))).
Proof.
  intros.
  ring.
Qed.
