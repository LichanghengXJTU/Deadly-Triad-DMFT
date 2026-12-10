From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0036_ngq_step05_trace_Q_parameters :
  forall (kc ka ceta Bbatch Pbridge a1 a2 b1 b2 e1 e2 : R),
  0 < Bbatch ->
  (kc ^ 2 / Bbatch ^ 2) * (a1 ^ 2 + a2 ^ 2 + 2 * Pbridge * a1 * a2) =
  (1 / Bbatch ^ 2) * ((kc * a1) ^ 2 + (kc * a2) ^ 2 + 2 * Pbridge * (kc * a1) * (kc * a2)) /\
  (ka ^ 2 / Bbatch ^ 2) * (b1 ^ 2 + b2 ^ 2 + 2 * Pbridge * b1 * b2) =
  (1 / Bbatch ^ 2) * ((ka * b1) ^ 2 + (ka * b2) ^ 2 + 2 * Pbridge * (ka * b1) * (ka * b2)) /\
  (kc * ka / Bbatch ^ 2) * (a1 * b1 + a2 * b2 + Pbridge * (a1 * b2 + a2 * b1)) =
  (1 / Bbatch ^ 2) * ((kc * a1) * (ka * b1) + (kc * a2) * (ka * b2) + Pbridge * ((kc * a1) * (ka * b2) + (kc * a2) * (ka * b1))) /\
  (kc * ceta / Bbatch ^ 2) * (a1 * e1 + a2 * e2 + Pbridge * (a1 * e2 + a2 * e1)) =
  (1 / Bbatch ^ 2) * ((kc * a1) * (ceta * e1) + (kc * a2) * (ceta * e2) + Pbridge * ((kc * a1) * (ceta * e2) + (kc * a2) * (ceta * e1))) /\
  (ceta ^ 2 / Bbatch ^ 2) * (e1 ^ 2 + e2 ^ 2 + 2 * Pbridge * e1 * e2) =
  (1 / Bbatch ^ 2) * ((ceta * e1) ^ 2 + (ceta * e2) ^ 2 + 2 * Pbridge * (ceta * e1) * (ceta * e2)).
Proof.
  intros kc ka ceta Bbatch Pbridge a1 a2 b1 b2 e1 e2 HB.
  assert (HB2 : Bbatch ^ 2 <> 0).
  { apply Rgt_not_eq.
    replace (Bbatch ^ 2) with (Bbatch * Bbatch) by ring.
    apply Rmult_lt_0_compat; lra. }
  repeat split; field; try exact HB2; try lra; try (apply Rgt_not_eq; lra); ring.
Qed.
