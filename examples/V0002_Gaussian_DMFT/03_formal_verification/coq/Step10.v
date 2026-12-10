From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0002_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q b p0 p1 m0 m1 W0 W1 cbar c_start h_step u1 u2 v1 v2 : R),
  0 < B ->
  p1 = 1 - p0 ->
  cbar = p0 * m0 + p1 * m1 ->
  (P + P*A + A*P + (1/B)*(Q - b*b) + ((B - 1)/B)*(A*P*A)
     = (1 + A)*P*(1 + A) + (1/B)*(Q - b*b - A*P*A))
  /\ (p0*(W0 + (m0 - cbar)*(m0 - cbar)) + p1*(W1 + (m1 - cbar)*(m1 - cbar))
     = p0*(W0 + m0*m0) + p1*(W1 + m1*m1) - cbar*cbar)
  /\ (((B * c_start + h_step) - h_step) / B = c_start)
  /\ ((u1*v1 + u2*v2)*(u1*v1 + u2*v2) + (u1*v2 - u2*v1)*(u1*v2 - u2*v1)
     = (u1*u1 + u2*u2)*(v1*v1 + v2*v2)).
Proof.
  intros B P A Q b p0 p1 m0 m1 W0 W1 cbar c_start h_step u1 u2 v1 v2 HB Hp Hc.
  repeat split.
  - field; lra.
  - rewrite Hp in Hc.
    rewrite Hp.
    rewrite Hc.
    ring.
  - field; lra.
  - ring.
Qed.
