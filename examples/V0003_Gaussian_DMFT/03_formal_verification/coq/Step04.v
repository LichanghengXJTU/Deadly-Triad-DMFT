From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0003_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R)
         (J1 J2 J3 K11 K22 K33 K12 K13 K23 : R),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * (J1 ^ 2 * K11 + J2 ^ 2 * K22 + J3 ^ 2 * K33
                    + 2 * J1 * J2 * K12 + 2 * J1 * J3 * K13 + 2 * J2 * J3 * K23)
       = - (1 / 2) * J1 ^ 2 * K11 - (1 / 2) * J2 ^ 2 * K22
         - (1 / 2) * J3 ^ 2 * K33 - J1 * J2 * K12
         - J1 * J3 * K13 - J2 * J3 * K23).
Proof.
  intros D K_dim L_mat q J1 J2 J3 K11 K22 K33 K12 K13 K23.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - field; lra.
Qed.
