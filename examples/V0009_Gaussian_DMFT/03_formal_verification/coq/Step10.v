From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.
Definition frob2 (a b c d : R) : R :=
  a * a + b * b + c * c + d * d.
Definition frob_lhs (f11 f12 f21 f22 g11 g12 g21 g22 v11 v12 v21 v22 : R) : R :=
  frob2
    (f11 * (v11 * g11 + v12 * g21) + f21 * (v21 * g11 + v22 * g21))
    (f11 * (v11 * g12 + v12 * g22) + f21 * (v21 * g12 + v22 * g22))
    (f12 * (v11 * g11 + v12 * g21) + f22 * (v21 * g11 + v22 * g21))
    (f12 * (v11 * g12 + v12 * g22) + f22 * (v21 * g12 + v22 * g22)).
Definition frob_rhs (f11 f12 f21 f22 g11 g12 g21 g22 v11 v12 v21 v22 : R) : R :=
  (((f11 * f11 + f12 * f12)
      * (v11 * (g11 * g11 + g12 * g12)
         + v12 * (g11 * g21 + g12 * g22))
     + (f11 * f21 + f12 * f22)
      * (v21 * (g11 * g11 + g12 * g12)
         + v22 * (g11 * g21 + g12 * g22))) * v11)
  + (((f11 * f11 + f12 * f12)
      * (v11 * (g11 * g21 + g12 * g22)
         + v12 * (g21 * g21 + g22 * g22))
     + (f11 * f21 + f12 * f22)
      * (v21 * (g11 * g21 + g12 * g22)
         + v22 * (g21 * g21 + g22 * g22))) * v12)
  + (((f11 * f21 + f12 * f22)
      * (v11 * (g11 * g11 + g12 * g12)
         + v12 * (g11 * g21 + g12 * g22))
     + (f21 * f21 + f22 * f22)
      * (v21 * (g11 * g11 + g12 * g12)
         + v22 * (g11 * g21 + g12 * g22))) * v21)
  + (((f11 * f21 + f12 * f22)
      * (v11 * (g11 * g21 + g12 * g22)
         + v12 * (g21 * g21 + g22 * g22))
     + (f21 * f21 + f22 * f22)
      * (v21 * (g11 * g21 + g12 * g22)
         + v22 * (g21 * g21 + g22 * g22))) * v22).
Theorem v0009_step10_closed_macro_evolution_and_symmetry :
  forall (B p a q b : R)
         (p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R)
         (p0 mu0 mu1 W0 W1 cbar c_start h_step i j : R)
         (f11 f12 f21 f22 g11 g12 g21 g22 v11 v12 v21 v22 : R),
    B <> 0 ->
    cbar = p0 * mu0 + (1 - p0) * mu1 ->
    (and
      (p + (p * a + a * p) + (1 / B) * (q - b * b)
         + ((B - 1) / B) * (a * p * a)
       = (1 + a) * p * (1 + a)
         + (1 / B) * (q - b * b - a * p * a))
      (and
        (p12 + (p11 * a21 + p12 * a22) + (a11 * p12 + a12 * p22)
           + (1 / B) * (q12 - b1 * b2
                - ((a11 * p11 + a12 * p12) * a21
                   + (a11 * p12 + a12 * p22) * a22))
         = p12 + (p12 * a11 + p22 * a12) + (a21 * p11 + a22 * p12)
           + (1 / B) * (q12 - b1 * b2
                - ((a21 * p11 + a22 * p12) * a11
                   + (a21 * p12 + a22 * p22) * a12)))
        (and
          (p0 * (W0 + (mu0 - cbar) * (mu0 - cbar))
             + (1 - p0) * (W1 + (mu1 - cbar) * (mu1 - cbar))
           = p0 * (W0 + mu0 * mu0)
             + (1 - p0) * (W1 + mu1 * mu1)
             - cbar * cbar)
          (and
            (c_start + (i + j) * h_step
             = (c_start + i * h_step) + j * h_step)
            (frob_lhs f11 f12 f21 f22 g11 g12 g21 g22 v11 v12 v21 v22
             = frob_rhs f11 f12 f21 f22 g11 g12 g21 g22 v11 v12 v21 v22))))).
Proof.
  intros B p a q b p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2
         p0 mu0 mu1 W0 W1 cbar c_start h_step i j
         f11 f12 f21 f22 g11 g12 g21 g22 v11 v12 v21 v22
         HB Hcbar.
  repeat split.
  - field; lra.
  - field; lra.
  - rewrite Hcbar. ring.
  - ring.
  - unfold frob_lhs, frob2, frob_rhs. ring.
Qed.
