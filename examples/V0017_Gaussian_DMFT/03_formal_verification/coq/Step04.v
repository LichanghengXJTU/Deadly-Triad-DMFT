From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0017_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R)
         (J1 J2 J3 K11 K12 K13 K22 K23 K33 : R),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2 +
        2 * (K12 * J1 * J2) + 2 * (K13 * J1 * J3) +
        2 * (K23 * J2 * J3))
     = - (1 / 2) * K11 * J1 ^ 2 - (1 / 2) * K22 * J2 ^ 2 -
       (1 / 2) * K33 * J3 ^ 2 - K12 * J1 * J2 -
       K13 * J1 * J3 - K23 * J2 * J3).
Proof.
  intros.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - field; lra.
Qed.
