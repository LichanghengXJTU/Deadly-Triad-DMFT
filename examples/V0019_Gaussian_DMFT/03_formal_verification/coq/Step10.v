From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0019_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q1 Sig : R)
         (p0 p1 m0 m1 W0 W1 : R)
         (q00 q01 q10 q11 : R)
         (phi psi v : R),
    B <> 0 ->
    p0 + p1 = 1 ->
    q00 + q01 = 1 ->
    q10 + q11 = 1 ->
    (P + P * A + A * P + (1 / B) * (Q1 - Sig) +
       ((B - 1) / B) * (A * P * A)
     = (1 + A) * P * (1 + A) +
       (1 / B) * (Q1 - Sig - A * P * A))
    /\ (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
        p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
        = p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
          (p0 * m0 + p1 * m1) ^ 2)
    /\ (p0 * (q00 + q01) + p1 * (q10 + q11) = 1)
    /\ ((phi * v * psi) * (phi * v * psi)
        = (phi * phi) * v * (psi * psi) * v).
Proof.
  intros B P A Q1 Sig p0 p1 m0 m1 W0 W1 q00 q01 q10 q11 phi psi v
         HB Hp Hq0 Hq1.
  repeat split.
  - field; try exact HB; try lra; ring.
  - assert (Hp1 : p1 = 1 - p0) by lra.
    subst p1.
    ring.
  - rewrite Hq0, Hq1.
    lra.
  - ring.
Qed.
