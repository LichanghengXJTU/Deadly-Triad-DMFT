From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0025_ngq_step07_kernel_span_projection :
  forall (k11 k12 k22 c1 c2 : R),
    (forall (h1 h2 : R),
       (c1 + h1) * (k11 * (c1 + h1) + k12 * (c2 + h2))
       + (c2 + h2) * (k12 * (c1 + h1) + k22 * (c2 + h2))
       =
       (c1 * (k11 * c1 + k12 * c2) +
        c2 * (k12 * c1 + k22 * c2))
       + (h1 * (k11 * c1 + k12 * c2) +
          h2 * (k12 * c1 + k22 * c2))
       + (h1 * (k11 * c1 + k12 * c2) +
          h2 * (k12 * c1 + k22 * c2))
       + (h1 * (k11 * h1 + k12 * h2) +
          h2 * (k12 * h1 + k22 * h2))) /\
    ((k11 * c1 + k12 * c2 = c1 * k11 + c2 * k12) /\
     (k12 * c1 + k22 * c2 = c1 * k12 + c2 * k22)).
Proof.
  intros k11 k12 k22 c1 c2.
  split.
  - intros h1 h2.
    ring.
  - split; ring.
Qed.
