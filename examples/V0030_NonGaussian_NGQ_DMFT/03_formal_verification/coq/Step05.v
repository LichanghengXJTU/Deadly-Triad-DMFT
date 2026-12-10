From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0030_ngq_step05_trace_Q_parameters :
  forall kc ka Qwwbase Qppbase Qwpbase : R,
    (kc ^ 2 * Qwwbase) * (ka ^ 2 * Qppbase) -
    (kc * ka * Qwpbase) * (kc * ka * Qwpbase) =
    kc ^ 2 * ka ^ 2 *
      (Qwwbase * Qppbase - Qwpbase * Qwpbase).
Proof.
  intros.
  ring.
Qed.
