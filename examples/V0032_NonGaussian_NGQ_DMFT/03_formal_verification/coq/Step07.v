From Coq Require Import Reals Lra.
Open Scope R_scope.

Theorem v0032_ngq_step07_kernel_span_projection :
  forall (k11 k12 k21 k22 c1 c2 : R),
    (((c1 * k11 + c2 * k12, c1 * k21 + c2 * k22) : R * R)
     =
     ((k11 * c1 + k12 * c2, k21 * c1 + k22 * c2) : R * R)).
Proof.
  intros k11 k12 k21 k22 c1 c2.
  assert (H1 : c1 * k11 + c2 * k12 = k11 * c1 + k12 * c2) by ring.
  assert (H2 : c1 * k21 + c2 * k22 = k21 * c1 + k22 * c2) by ring.
  rewrite H1, H2.
  reflexivity.
Qed.
