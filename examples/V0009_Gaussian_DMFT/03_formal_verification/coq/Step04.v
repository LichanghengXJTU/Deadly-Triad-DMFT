From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0009_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R)
         (K11 K22 K33 K12 K13 K23 J1 J2 J3 : R),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       (J1 * (K11 * J1 + K12 * J2 + K13 * J3) +
        J2 * (K12 * J1 + K22 * J2 + K23 * J3) +
        J3 * (K13 * J1 + K23 * J2 + K33 * J3))
     =
     - (1 / 2) *
       (K11 * J1 * J1 + K22 * J2 * J2 + K33 * J3 * J3 +
        2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 + 2 * K23 * J2 * J3)).
Proof.
  intros.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - ring.
Qed.
