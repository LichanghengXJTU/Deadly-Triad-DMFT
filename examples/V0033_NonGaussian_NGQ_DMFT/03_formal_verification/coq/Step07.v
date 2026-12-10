From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.

Open Scope R_scope.

Theorem v0033_ngq_step07_kernel_span_projection :
  forall (k11 k12 k21 k22 cw1 cw2 : R),
    (cw1 * k11 + cw2 * k12 = k11 * cw1 + k12 * cw2) /\
    (cw1 * k21 + cw2 * k22 = k21 * cw1 + k22 * cw2) /\
    ((cw1 * k11 + cw2 * k12 - (k11 * cw1 + k12 * cw2)) *
     (cw1 * k11 + cw2 * k12 - (k11 * cw1 + k12 * cw2)) +
     (cw1 * k21 + cw2 * k22 - (k21 * cw1 + k22 * cw2)) *
     (cw1 * k21 + cw2 * k22 - (k21 * cw1 + k22 * cw2)) = 0).
Proof.
  intros k11 k12 k21 k22 cw1 cw2.
  split.
  - ring.
  - split.
    + ring.
    + ring.
Qed.
