From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

(* Step 5 (V0035): trace-modulated collective order parameters (H, U, Q).
   Certification of the Wolfram WLS identity ngq_step05_trace_Q_order_params:
   the grouped quadratic order-parameter sum equals its expanded component form. *)

Theorem v0035_ngq_step05_trace_Q_parameters :
  forall (kc ka h1 h2 p1 p2 m1 m2 : R),
    kc ^ 2 * (h1 + h2) ^ 2
    + ka ^ 2 * (p1 + p2) ^ 2
    + kc * ka * ((h1 + h2) * (p1 + p2))
    + ka ^ 2 * (m1 + m2) ^ 2
    + ka ^ 2 * ((p1 + p2) * (m1 + m2))
    + kc * ka * ((h1 + h2) * (m1 + m2))
    =
    kc ^ 2 * (h1 ^ 2 + 2 * h1 * h2 + h2 ^ 2)
    + ka ^ 2 * (p1 ^ 2 + 2 * p1 * p2 + p2 ^ 2)
    + kc * ka * (h1 * p1 + h1 * p2 + h2 * p1 + h2 * p2)
    + ka ^ 2 * (m1 ^ 2 + 2 * m1 * m2 + m2 ^ 2)
    + ka ^ 2 * (p1 * m1 + p1 * m2 + p2 * m1 + p2 * m2)
    + kc * ka * (h1 * m1 + h1 * m2 + h2 * m1 + h2 * m2).
Proof.
  intros kc ka h1 h2 p1 p2 m1 m2.
  ring.
Qed.
