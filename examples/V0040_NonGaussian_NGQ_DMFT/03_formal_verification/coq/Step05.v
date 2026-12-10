From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0040_ngq_step05_trace_Q_parameters :
  forall H1 H2 U1 U2 : R,
    ((H1 ^ 2 + H2 ^ 2) / 2) * ((U1 ^ 2 + U2 ^ 2) / 2) -
    ((H1 * U1 + H2 * U2) / 2) ^ 2 =
    (H1 * U2 - H2 * U1) ^ 2 / 4.
Proof.
  intros H1 H2 U1 U2.
  field; repeat split; try lra; try nra; try ring.
Qed.
