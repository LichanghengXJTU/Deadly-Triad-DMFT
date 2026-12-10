From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0004_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : Vec),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (forall (J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R),
       - (1 / 2) *
         (J1 * (J1 * K11 + J2 * K12 + J3 * K13 + J4 * K14) +
          J2 * (J1 * K12 + J2 * K22 + J3 * K23 + J4 * K24) +
          J3 * (J1 * K13 + J2 * K23 + J3 * K33 + J4 * K34) +
          J4 * (J1 * K14 + J2 * K24 + J3 * K34 + J4 * K44))
       = - (1 / 2) *
         (J1 ^ 2 * K11 + J2 ^ 2 * K22 + J3 ^ 2 * K33 + J4 ^ 2 * K44 +
          2 * J1 * J2 * K12 + 2 * J1 * J3 * K13 + 2 * J1 * J4 * K14 +
          2 * J2 * J3 * K23 + 2 * J2 * J4 * K24 + 2 * J3 * J4 * K34)).
Proof.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - intros.
    replace (J1 * (J1 * K11 + J2 * K12 + J3 * K13 + J4 * K14) +
             J2 * (J1 * K12 + J2 * K22 + J3 * K23 + J4 * K24) +
             J3 * (J1 * K13 + J2 * K23 + J3 * K33 + J4 * K34) +
             J4 * (J1 * K14 + J2 * K24 + J3 * K34 + J4 * K44))
      with (J1 ^ 2 * K11 + J2 ^ 2 * K22 + J3 ^ 2 * K33 + J4 ^ 2 * K44 +
            2 * J1 * J2 * K12 + 2 * J1 * J3 * K13 + 2 * J1 * J4 * K14 +
            2 * J2 * J3 * K23 + 2 * J2 * J4 * K24 + 2 * J3 * J4 * K34)
      by ring.
    reflexivity.
Qed.
