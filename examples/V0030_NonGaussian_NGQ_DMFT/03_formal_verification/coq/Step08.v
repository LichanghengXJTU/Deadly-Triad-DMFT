From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0030_ngq_step08_functional_measure_pushforward :
  forall (q11 q12 q22 l1 l2 : R),
    q11 * q22 - q12 ^ 2 <> 0 ->
    forall (w1 w2 K11 K13 K21 K23 K31 K33 : R),
      ( (1 / (q11 * q22 - q12 ^ 2)) *
          (l1 * (q22 * l1 - q12 * l2) +
           l2 * (q11 * l2 - q12 * l1))
        = (q22 * l1 ^ 2 - 2 * q12 * l1 * l2 + q11 * l2 ^ 2) /
          (q11 * q22 - q12 ^ 2) ) /\
      ( (w1 * K11 + w2 * K21 + (1 - w1 - w2) * K31
         + (w1 * (1 - K11 - K13) +
            w2 * (1 - K21 - K23) +
            (1 - w1 - w2) * (1 - K31 - K33))
         + (w1 * K13 + w2 * K23 + (1 - w1 - w2) * K33))
        = w1 + w2 + (1 - w1 - w2) ).
Proof.
  intros q11 q12 q22 l1 l2 Hdet w1 w2 K11 K13 K21 K23 K31 K33.
  split.
  - field; try exact Hdet; nra.
  - ring.
Qed.
