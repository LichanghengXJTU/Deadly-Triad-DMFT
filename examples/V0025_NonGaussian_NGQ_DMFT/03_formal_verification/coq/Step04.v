From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0025_ngq_step04_trace_36_term_expansion :
  forall (c a1 a2 a3 a4 a5 a6
             k11 k12 k13 k14 k15 k16
             k21 k22 k23 k24 k25 k26
             k31 k32 k33 k34 k35 k36
             k41 k42 k43 k44 k45 k46
             k51 k52 k53 k54 k55 k56
             k61 k62 k63 k64 k65 k66 : R),
    c *
      (a1 * (k11 * a1 + k12 * a2 + k13 * a3 + k14 * a4 + k15 * a5 + k16 * a6) +
       a2 * (k21 * a1 + k22 * a2 + k23 * a3 + k24 * a4 + k25 * a5 + k26 * a6) +
       a3 * (k31 * a1 + k32 * a2 + k33 * a3 + k34 * a4 + k35 * a5 + k36 * a6) +
       a4 * (k41 * a1 + k42 * a2 + k43 * a3 + k44 * a4 + k45 * a5 + k46 * a6) +
       a5 * (k51 * a1 + k52 * a2 + k53 * a3 + k54 * a4 + k55 * a5 + k56 * a6) +
       a6 * (k61 * a1 + k62 * a2 + k63 * a3 + k64 * a4 + k65 * a5 + k66 * a6))
    =
    c *
      (k11 * a1 * a1 + k12 * a1 * a2 + k13 * a1 * a3 + k14 * a1 * a4 + k15 * a1 * a5 + k16 * a1 * a6 +
       k21 * a2 * a1 + k22 * a2 * a2 + k23 * a2 * a3 + k24 * a2 * a4 + k25 * a2 * a5 + k26 * a2 * a6 +
       k31 * a3 * a1 + k32 * a3 * a2 + k33 * a3 * a3 + k34 * a3 * a4 + k35 * a3 * a5 + k36 * a3 * a6 +
       k41 * a4 * a1 + k42 * a4 * a2 + k43 * a4 * a3 + k44 * a4 * a4 + k45 * a4 * a5 + k46 * a4 * a6 +
       k51 * a5 * a1 + k52 * a5 * a2 + k53 * a5 * a3 + k54 * a5 * a4 + k55 * a5 * a5 + k56 * a5 * a6 +
       k61 * a6 * a1 + k62 * a6 * a2 + k63 * a6 * a3 + k64 * a6 * a4 + k65 * a6 * a5 + k66 * a6 * a6).
Proof.
  intros.
  ring.
Qed.
