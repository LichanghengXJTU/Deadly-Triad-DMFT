From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0035_ngq_step08_functional_measure_pushforward :
  forall (s11 s12 s22 x1 x2 w1 w2 t12 t22 : R),
    s11 * s22 - s12 ^ 2 <> 0 ->
    (x1 * ((s22 * x1 - s12 * x2) / (s11 * s22 - s12 ^ 2)) +
     x2 * ((s11 * x2 - s12 * x1) / (s11 * s22 - s12 ^ 2))
     = (s22 * x1 ^ 2 - 2 * s12 * x1 * x2 + s11 * x2 ^ 2) /
       (s11 * s22 - s12 ^ 2)) /\
    (((1 - t12) * w1 + (1 - t22) * w2) +
     (t12 * w1 + t22 * w2) = w1 + w2) /\
    (w1 + w2 = 1 ->
     (((1 - t12) * w1 + (1 - t22) * w2) +
      (t12 * w1 + t22 * w2) = 1)).
Proof.
  intros s11 s12 s22 x1 x2 w1 w2 t12 t22 Hdet.
  split.
  - field; exact Hdet.
  - split.
    + ring.
    + intros Hw.
      replace (((1 - t12) * w1 + (1 - t22) * w2) +
               (t12 * w1 + t22 * w2)) with (w1 + w2) by ring.
      exact Hw.
Qed.
