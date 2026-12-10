From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Theorem v0040_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (Irate Tmax R_ens u1 u2 u3
          a1 a2 b11 b12 b21 b22 b31 b32
          m11 m12 m21 m22 : R),
    Irate <> 0 ->
    Tmax = ln R_ens / Irate ->
    u1 + u2 + u3 <> 0 ->
    (Irate * Tmax = ln R_ens) /\
    (u1 / (u1 + u2 + u3) + u2 / (u1 + u2 + u3) + u3 / (u1 + u2 + u3) = 1) /\
    ((a1 ^ 2 + a2 ^ 2) *
       ((m11 * b11 + m12 * b12) * (m21 * b11 + m22 * b12) +
        (m11 * b21 + m12 * b22) * (m21 * b21 + m22 * b22) +
        (m11 * b31 + m12 * b32) * (m21 * b31 + m22 * b32)) =
     (a1 ^ 2 + a2 ^ 2) *
       (m11 * m21 * (b11 ^ 2 + b21 ^ 2 + b31 ^ 2) +
        (m11 * m22 + m12 * m21) * (b11 * b12 + b21 * b22 + b31 * b32) +
        m12 * m22 * (b12 ^ 2 + b22 ^ 2 + b32 ^ 2))).
Proof.
  intros Irate Tmax R_ens u1 u2 u3
         a1 a2 b11 b12 b21 b22 b31 b32
         m11 m12 m21 m22 Hrate HTmax Hden.
  repeat split.
  - rewrite HTmax. field; exact Hrate.
  - field; exact Hden.
  - ring.
Qed.
