From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0033_ngq_step08_functional_measure_pushforward :
  forall (q11 q12 q22 l1 l2 x1 x2 : R),
    q11 * q22 - q12 ^ 2 <> 0 ->
    l1 = q11 * x1 + q12 * x2 ->
    l2 = q12 * x1 + q22 * x2 ->
    ((q22 * l1 ^ 2 - 2 * q12 * l1 * l2 + q11 * l2 ^ 2) /
       (q11 * q22 - q12 ^ 2) = l1 * x1 + l2 * x2)
    /\
    (forall (w1 w2 p11 p12 p21 p22 p31 p32 : R),
       (p11 * w1 + p21 * w2 + p31 * (1 - w1 - w2))
       + (p12 * w1 + p22 * w2 + p32 * (1 - w1 - w2))
       + ((1 - p11 - p12) * w1
          + (1 - p21 - p22) * w2
          + (1 - p31 - p32) * (1 - w1 - w2))
       = 1).
Proof.
  intros q11 q12 q22 l1 l2 x1 x2 Hdet Hl1 Hl2.
  split.
  - rewrite Hl1, Hl2.
    field; try assumption; try lra; try nra; try ring.
  - intros w1 w2 p11 p12 p21 p22 p31 p32.
    ring.
Qed.
