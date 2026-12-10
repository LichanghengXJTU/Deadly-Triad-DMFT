From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0026_step04_gaussian_bilinear_expansion :
  forall (S_kin J1 J2 J3 J4 K11 K12 K21 K22 : R),
    S_kin - (1 / 2) *
      (J1 * (K11 * J1 + K12 * J2 + 0 * J3 + 0 * J4) +
       J2 * (K21 * J1 + K22 * J2 + 0 * J3 + 0 * J4) +
       J3 * (0 * J1 + 0 * J2 + K11 * J3 + K12 * J4) +
       J4 * (0 * J1 + 0 * J2 + K21 * J3 + K22 * J4)) =
    S_kin - (1 / 2) *
      (J1 * J1 * K11 + J1 * J2 * K12 +
       J2 * J1 * K21 + J2 * J2 * K22 +
       J3 * J3 * K11 + J3 * J4 * K12 +
       J4 * J3 * K21 + J4 * J4 * K22).
Proof.
  intros.
  field; lra.
Qed.
