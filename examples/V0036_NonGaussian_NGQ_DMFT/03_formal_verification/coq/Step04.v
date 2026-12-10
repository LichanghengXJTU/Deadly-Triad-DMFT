From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0036_ngq_step04_trace_36_term_expansion :
  forall (s1 s2 s3 s4 s5 s6 : R)
         (k11 k12 k13 k14 k15 k16
          k21 k22 k23 k24 k25 k26
          k31 k32 k33 k34 k35 k36
          k41 k42 k43 k44 k45 k46
          k51 k52 k53 k54 k55 k56
          k61 k62 k63 k64 k65 k66 : R),
  ((1 : R) / 2) *
    (s1 * (k11 * s1 + k12 * s2 + k13 * s3 + k14 * s4 + k15 * s5 + k16 * s6) +
     s2 * (k21 * s1 + k22 * s2 + k23 * s3 + k24 * s4 + k25 * s5 + k26 * s6) +
     s3 * (k31 * s1 + k32 * s2 + k33 * s3 + k34 * s4 + k35 * s5 + k36 * s6) +
     s4 * (k41 * s1 + k42 * s2 + k43 * s3 + k44 * s4 + k45 * s5 + k46 * s6) +
     s5 * (k51 * s1 + k52 * s2 + k53 * s3 + k54 * s4 + k55 * s5 + k56 * s6) +
     s6 * (k61 * s1 + k62 * s2 + k63 * s3 + k64 * s4 + k65 * s5 + k66 * s6)) =
  ((1 : R) / 2) *
    (s1 * (k11 * s1) + s1 * (k12 * s2) + s1 * (k13 * s3) + s1 * (k14 * s4) + s1 * (k15 * s5) + s1 * (k16 * s6) +
     s2 * (k21 * s1) + s2 * (k22 * s2) + s2 * (k23 * s3) + s2 * (k24 * s4) + s2 * (k25 * s5) + s2 * (k26 * s6) +
     s3 * (k31 * s1) + s3 * (k32 * s2) + s3 * (k33 * s3) + s3 * (k34 * s4) + s3 * (k35 * s5) + s3 * (k36 * s6) +
     s4 * (k41 * s1) + s4 * (k42 * s2) + s4 * (k43 * s3) + s4 * (k44 * s4) + s4 * (k45 * s5) + s4 * (k46 * s6) +
     s5 * (k51 * s1) + s5 * (k52 * s2) + s5 * (k53 * s3) + s5 * (k54 * s4) + s5 * (k55 * s5) + s5 * (k56 * s6) +
     s6 * (k61 * s1) + s6 * (k62 * s2) + s6 * (k63 * s3) + s6 * (k64 * s4) + s6 * (k65 * s5) + s6 * (k66 * s6)).
Proof.
  intros s1 s2 s3 s4 s5 s6
         k11 k12 k13 k14 k15 k16
         k21 k22 k23 k24 k25 k26
         k31 k32 k33 k34 k35 k36
         k41 k42 k43 k44 k45 k46
         k51 k52 k53 k54 k55 k56
         k61 k62 k63 k64 k65 k66.
  assert (H :
    s1 * (k11 * s1 + k12 * s2 + k13 * s3 + k14 * s4 + k15 * s5 + k16 * s6) +
    s2 * (k21 * s1 + k22 * s2 + k23 * s3 + k24 * s4 + k25 * s5 + k26 * s6) +
    s3 * (k31 * s1 + k32 * s2 + k33 * s3 + k34 * s4 + k35 * s5 + k36 * s6) +
    s4 * (k41 * s1 + k42 * s2 + k43 * s3 + k44 * s4 + k45 * s5 + k46 * s6) +
    s5 * (k51 * s1 + k52 * s2 + k53 * s3 + k54 * s4 + k55 * s5 + k56 * s6) +
    s6 * (k61 * s1 + k62 * s2 + k63 * s3 + k64 * s4 + k65 * s5 + k66 * s6) =
    s1 * (k11 * s1) + s1 * (k12 * s2) + s1 * (k13 * s3) + s1 * (k14 * s4) + s1 * (k15 * s5) + s1 * (k16 * s6) +
    s2 * (k21 * s1) + s2 * (k22 * s2) + s2 * (k23 * s3) + s2 * (k24 * s4) + s2 * (k25 * s5) + s2 * (k26 * s6) +
    s3 * (k31 * s1) + s3 * (k32 * s2) + s3 * (k33 * s3) + s3 * (k34 * s4) + s3 * (k35 * s5) + s3 * (k36 * s6) +
    s4 * (k41 * s1) + s4 * (k42 * s2) + s4 * (k43 * s3) + s4 * (k44 * s4) + s4 * (k45 * s5) + s4 * (k46 * s6) +
    s5 * (k51 * s1) + s5 * (k52 * s2) + s5 * (k53 * s3) + s5 * (k54 * s4) + s5 * (k55 * s5) + s5 * (k56 * s6) +
    s6 * (k61 * s1) + s6 * (k62 * s2) + s6 * (k63 * s3) + s6 * (k64 * s4) + s6 * (k65 * s5) + s6 * (k66 * s6))
    by ring.
  rewrite H.
  reflexivity.
Qed.
