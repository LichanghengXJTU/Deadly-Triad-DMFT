From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0031_step10_closed_macro_evolution_and_symmetry :
  forall (B p0 p1 m0 m1 W0 W1 cbar A P Q b phi v psi : R),
    B <> 0 ->
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    (P + P * A + A * P + (1 / B) * (Q - b * b) + ((B - 1) / B) * (A * P * A)
       = (1 + A) * P * (1 + A) + (1 / B) * (Q - b * b - A * P * A))
    /\ (p0 * (W0 + (m0 - cbar) ^ 2) + p1 * (W1 + (m1 - cbar) ^ 2)
       = p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) - cbar ^ 2)
    /\ (P + P * A + A * P + (1 / 1) * (Q - b * b) + ((1 - 1) / 1) * (A * P * A)
       = P + P * A + A * P + Q - b * b)
    /\ ((phi * v * psi) * (phi * v * psi)
       = (phi * phi) * (v * v) * (psi * psi)).
Proof.
  intros B p0 p1 m0 m1 W0 W1 cbar A P Q b phi v psi HB Hp Hc.
  repeat split.
  - field; try assumption; ring.
  - assert (Hp' : p1 = 1 - p0) by lra.
    subst p1.
    rewrite Hc.
    ring.
  - replace (1 / 1) with 1 by field.
    replace ((1 - 1) / 1) with 0 by field.
    ring.
  - ring.
Qed.
