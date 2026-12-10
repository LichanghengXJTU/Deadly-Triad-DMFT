From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0033_ngq_step04_trace_36_term_expansion :
  forall (q1 q2 q3 q4 q5 q6 : R)
         (K11 K12 K13 K14 K15 K16 : R)
         (K21 K22 K23 K24 K25 K26 : R)
         (K31 K32 K33 K34 K35 K36 : R)
         (K41 K42 K43 K44 K45 K46 : R)
         (K51 K52 K53 K54 K55 K56 : R)
         (K61 K62 K63 K64 K65 K66 : R),
  - (1 / 2) *
    (q1 * (K11 * q1 + K12 * q2 + K13 * q3 + K14 * q4 + K15 * q5 + K16 * q6) +
     q2 * (K21 * q1 + K22 * q2 + K23 * q3 + K24 * q4 + K25 * q5 + K26 * q6) +
     q3 * (K31 * q1 + K32 * q2 + K33 * q3 + K34 * q4 + K35 * q5 + K36 * q6) +
     q4 * (K41 * q1 + K42 * q2 + K43 * q3 + K44 * q4 + K45 * q5 + K46 * q6) +
     q5 * (K51 * q1 + K52 * q2 + K53 * q3 + K54 * q4 + K55 * q5 + K56 * q6) +
     q6 * (K61 * q1 + K62 * q2 + K63 * q3 + K64 * q4 + K65 * q5 + K66 * q6))
  =
  - (1 / 2) *
    (q1 * K11 * q1 + q1 * K12 * q2 + q1 * K13 * q3 + q1 * K14 * q4 + q1 * K15 * q5 + q1 * K16 * q6 +
     q2 * K21 * q1 + q2 * K22 * q2 + q2 * K23 * q3 + q2 * K24 * q4 + q2 * K25 * q5 + q2 * K26 * q6 +
     q3 * K31 * q1 + q3 * K32 * q2 + q3 * K33 * q3 + q3 * K34 * q4 + q3 * K35 * q5 + q3 * K36 * q6 +
     q4 * K41 * q1 + q4 * K42 * q2 + q4 * K43 * q3 + q4 * K44 * q4 + q4 * K45 * q5 + q4 * K46 * q6 +
     q5 * K51 * q1 + q5 * K52 * q2 + q5 * K53 * q3 + q5 * K54 * q4 + q5 * K55 * q5 + q5 * K56 * q6 +
     q6 * K61 * q1 + q6 * K62 * q2 + q6 * K63 * q3 + q6 * K64 * q4 + q6 * K65 * q5 + q6 * K66 * q6).
Proof.
  intros.
  assert (H :
    q1 * (K11 * q1 + K12 * q2 + K13 * q3 + K14 * q4 + K15 * q5 + K16 * q6) +
    q2 * (K21 * q1 + K22 * q2 + K23 * q3 + K24 * q4 + K25 * q5 + K26 * q6) +
    q3 * (K31 * q1 + K32 * q2 + K33 * q3 + K34 * q4 + K35 * q5 + K36 * q6) +
    q4 * (K41 * q1 + K42 * q2 + K43 * q3 + K44 * q4 + K45 * q5 + K46 * q6) +
    q5 * (K51 * q1 + K52 * q2 + K53 * q3 + K54 * q4 + K55 * q5 + K56 * q6) +
    q6 * (K61 * q1 + K62 * q2 + K63 * q3 + K64 * q4 + K65 * q5 + K66 * q6)
    =
    q1 * K11 * q1 + q1 * K12 * q2 + q1 * K13 * q3 + q1 * K14 * q4 + q1 * K15 * q5 + q1 * K16 * q6 +
    q2 * K21 * q1 + q2 * K22 * q2 + q2 * K23 * q3 + q2 * K24 * q4 + q2 * K25 * q5 + q2 * K26 * q6 +
    q3 * K31 * q1 + q3 * K32 * q2 + q3 * K33 * q3 + q3 * K34 * q4 + q3 * K35 * q5 + q3 * K36 * q6 +
    q4 * K41 * q1 + q4 * K42 * q2 + q4 * K43 * q3 + q4 * K44 * q4 + q4 * K45 * q5 + q4 * K46 * q6 +
    q5 * K51 * q1 + q5 * K52 * q2 + q5 * K53 * q3 + q5 * K54 * q4 + q5 * K55 * q5 + q5 * K56 * q6 +
    q6 * K61 * q1 + q6 * K62 * q2 + q6 * K63 * q3 + q6 * K64 * q4 + q6 * K65 * q5 + q6 * K66 * q6).
  { ring. }
  rewrite H.
  reflexivity.
Qed.
