From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0001_step04_gaussian_bilinear_expansion :
  forall (x1 x2 x3 delta J1 J2 J3 : R),
    - (1 / 2) *
      (J1 * (((1 + x1 * x1) + delta) * J1 +
             (1 + x1 * x2) * J2 +
             (1 + x1 * x3) * J3) +
       J2 * ((1 + x2 * x1) * J1 +
             ((1 + x2 * x2) + delta) * J2 +
             (1 + x2 * x3) * J3) +
       J3 * ((1 + x3 * x1) * J1 +
             (1 + x3 * x2) * J2 +
             ((1 + x3 * x3) + delta) * J3)) =
    - (1 / 2) *
      ((J1 + J2 + J3) * (J1 + J2 + J3) +
       (J1 * x1 + J2 * x2 + J3 * x3) *
       (J1 * x1 + J2 * x2 + J3 * x3) +
       delta * (J1 * J1 + J2 * J2 + J3 * J3)).
Proof.
  intros.
  assert (H :
    J1 * (((1 + x1 * x1) + delta) * J1 +
          (1 + x1 * x2) * J2 +
          (1 + x1 * x3) * J3) +
    J2 * ((1 + x2 * x1) * J1 +
          ((1 + x2 * x2) + delta) * J2 +
          (1 + x2 * x3) * J3) +
    J3 * ((1 + x3 * x1) * J1 +
          (1 + x3 * x2) * J2 +
          ((1 + x3 * x3) + delta) * J3) =
    ((J1 + J2 + J3) * (J1 + J2 + J3) +
     (J1 * x1 + J2 * x2 + J3 * x3) *
     (J1 * x1 + J2 * x2 + J3 * x3) +
     delta * (J1 * J1 + J2 * J2 + J3 * J3))) by ring.
  rewrite H.
  reflexivity.
Qed.
