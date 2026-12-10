From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0039_step04_gaussian_bilinear_expansion :
  forall (D Kdim : nat) (L : nat -> nat -> R) (q : nat -> R)
         (J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R),
    (- (1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D Kdim L) q)
    /\
    (- (1 / 2) *
       (K11 * J1 * J1 + K22 * J2 * J2 + K33 * J3 * J3 + K44 * J4 * J4
        + 2 * (K12 * J1 * J2) + 2 * (K13 * J1 * J3) + 2 * (K14 * J1 * J4)
        + 2 * (K23 * J2 * J3) + 2 * (K24 * J2 * J4) + 2 * (K34 * J3 * J4))
     =
     - (1 / 2) * K11 * J1 * J1 - K12 * J1 * J2 - K13 * J1 * J3 - K14 * J1 * J4
     - (1 / 2) * K22 * J2 * J2 - K23 * J2 * J3 - K24 * J2 * J4
     - (1 / 2) * K33 * J3 * J3 - K34 * J3 * J4
     - (1 / 2) * K44 * J4 * J4).
Proof.
  intros D Kdim L q J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - field; try lra; ring.
Qed.
