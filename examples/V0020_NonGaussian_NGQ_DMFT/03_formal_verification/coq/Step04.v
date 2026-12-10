From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0020_ngq_step04_trace_36_term_expansion :
  forall (f1 f2 f3 f4 f5 f6 j1 j2 j3 j4 j5 j6 : R),
    (f1 * j1 + f2 * j2 + f3 * j3 + f4 * j4 + f5 * j5 + f6 * j6) ^ 2 =
    f1 * f1 * j1 * j1 +
    f1 * f2 * j1 * j2 +
    f1 * f3 * j1 * j3 +
    f1 * f4 * j1 * j4 +
    f1 * f5 * j1 * j5 +
    f1 * f6 * j1 * j6 +
    f2 * f1 * j2 * j1 +
    f2 * f2 * j2 * j2 +
    f2 * f3 * j2 * j3 +
    f2 * f4 * j2 * j4 +
    f2 * f5 * j2 * j5 +
    f2 * f6 * j2 * j6 +
    f3 * f1 * j3 * j1 +
    f3 * f2 * j3 * j2 +
    f3 * f3 * j3 * j3 +
    f3 * f4 * j3 * j4 +
    f3 * f5 * j3 * j5 +
    f3 * f6 * j3 * j6 +
    f4 * f1 * j4 * j1 +
    f4 * f2 * j4 * j2 +
    f4 * f3 * j4 * j3 +
    f4 * f4 * j4 * j4 +
    f4 * f5 * j4 * j5 +
    f4 * f6 * j4 * j6 +
    f5 * f1 * j5 * j1 +
    f5 * f2 * j5 * j2 +
    f5 * f3 * j5 * j3 +
    f5 * f4 * j5 * j4 +
    f5 * f5 * j5 * j5 +
    f5 * f6 * j5 * j6 +
    f6 * f1 * j6 * j1 +
    f6 * f2 * j6 * j2 +
    f6 * f3 * j6 * j3 +
    f6 * f4 * j6 * j4 +
    f6 * f5 * j6 * j5 +
    f6 * f6 * j6 * j6.
Proof.
  intros.
  ring.
Qed.
