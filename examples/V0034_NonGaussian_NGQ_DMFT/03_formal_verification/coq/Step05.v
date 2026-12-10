From Coq Require Import Reals Lra Psatz.

Open Scope R_scope.

Theorem v0034_ngq_step05_trace_Q_parameters :
  forall kc ka sw1 sw2 sa1 sa2 : R,
    (kc * sw1 + ka * sa1) ^ 2 + (kc * sw2 + ka * sa2) ^ 2 =
    kc ^ 2 * (sw1 ^ 2 + sw2 ^ 2) +
    2 * (kc * ka) * (sw1 * sa1 + sw2 * sa2) +
    ka ^ 2 * (sa1 ^ 2 + sa2 ^ 2).
Proof.
  intros kc ka sw1 sw2 sa1 sa2.
  ring.
Qed.
