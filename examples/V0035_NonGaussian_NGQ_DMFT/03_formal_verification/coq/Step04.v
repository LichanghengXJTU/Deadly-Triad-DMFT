From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Lemma v0035_ngq_step04_trace_36_term_expansion_general :
  forall (c x1 x2 x3 x4 x5 x6 : R)
         (K11 K12 K13 K14 K15 K16 : R)
         (K21 K22 K23 K24 K25 K26 : R)
         (K31 K32 K33 K34 K35 K36 : R)
         (K41 K42 K43 K44 K45 K46 : R)
         (K51 K52 K53 K54 K55 K56 : R)
         (K61 K62 K63 K64 K65 K66 : R),
    c *
      (x1 * (K11 * x1 + K12 * x2 + K13 * x3 + K14 * x4 + K15 * x5 + K16 * x6)
     + x2 * (K21 * x1 + K22 * x2 + K23 * x3 + K24 * x4 + K25 * x5 + K26 * x6)
     + x3 * (K31 * x1 + K32 * x2 + K33 * x3 + K34 * x4 + K35 * x5 + K36 * x6)
     + x4 * (K41 * x1 + K42 * x2 + K43 * x3 + K44 * x4 + K45 * x5 + K46 * x6)
     + x5 * (K51 * x1 + K52 * x2 + K53 * x3 + K54 * x4 + K55 * x5 + K56 * x6)
     + x6 * (K61 * x1 + K62 * x2 + K63 * x3 + K64 * x4 + K65 * x5 + K66 * x6))
    =
    c *
      (x1 * K11 * x1 + x1 * K12 * x2 + x1 * K13 * x3 + x1 * K14 * x4 + x1 * K15 * x5 + x1 * K16 * x6
     + x2 * K21 * x1 + x2 * K22 * x2 + x2 * K23 * x3 + x2 * K24 * x4 + x2 * K25 * x5 + x2 * K26 * x6
     + x3 * K31 * x1 + x3 * K32 * x2 + x3 * K33 * x3 + x3 * K34 * x4 + x3 * K35 * x5 + x3 * K36 * x6
     + x4 * K41 * x1 + x4 * K42 * x2 + x4 * K43 * x3 + x4 * K44 * x4 + x4 * K45 * x5 + x4 * K46 * x6
     + x5 * K51 * x1 + x5 * K52 * x2 + x5 * K53 * x3 + x5 * K54 * x4 + x5 * K55 * x5 + x5 * K56 * x6
     + x6 * K61 * x1 + x6 * K62 * x2 + x6 * K63 * x3 + x6 * K64 * x4 + x6 * K65 * x5 + x6 * K66 * x6).
Proof.
  intros.
  ring.
Qed.

Theorem v0035_ngq_step04_trace_36_term_expansion :
  forall (x1 x2 x3 x4 x5 x6 : R)
         (K11 K12 K13 K14 K15 K16 : R)
         (K21 K22 K23 K24 K25 K26 : R)
         (K31 K32 K33 K34 K35 K36 : R)
         (K41 K42 K43 K44 K45 K46 : R)
         (K51 K52 K53 K54 K55 K56 : R)
         (K61 K62 K63 K64 K65 K66 : R),
    (1 / 2) *
      (x1 * (K11 * x1 + K12 * x2 + K13 * x3 + K14 * x4 + K15 * x5 + K16 * x6)
     + x2 * (K21 * x1 + K22 * x2 + K23 * x3 + K24 * x4 + K25 * x5 + K26 * x6)
     + x3 * (K31 * x1 + K32 * x2 + K33 * x3 + K34 * x4 + K35 * x5 + K36 * x6)
     + x4 * (K41 * x1 + K42 * x2 + K43 * x3 + K44 * x4 + K45 * x5 + K46 * x6)
     + x5 * (K51 * x1 + K52 * x2 + K53 * x3 + K54 * x4 + K55 * x5 + K56 * x6)
     + x6 * (K61 * x1 + K62 * x2 + K63 * x3 + K64 * x4 + K65 * x5 + K66 * x6))
    =
    (1 / 2) *
      (x1 * K11 * x1 + x1 * K12 * x2 + x1 * K13 * x3 + x1 * K14 * x4 + x1 * K15 * x5 + x1 * K16 * x6
     + x2 * K21 * x1 + x2 * K22 * x2 + x2 * K23 * x3 + x2 * K24 * x4 + x2 * K25 * x5 + x2 * K26 * x6
     + x3 * K31 * x1 + x3 * K32 * x2 + x3 * K33 * x3 + x3 * K34 * x4 + x3 * K35 * x5 + x3 * K36 * x6
     + x4 * K41 * x1 + x4 * K42 * x2 + x4 * K43 * x3 + x4 * K44 * x4 + x4 * K45 * x5 + x4 * K46 * x6
     + x5 * K51 * x1 + x5 * K52 * x2 + x5 * K53 * x3 + x5 * K54 * x4 + x5 * K55 * x5 + x5 * K56 * x6
     + x6 * K61 * x1 + x6 * K62 * x2 + x6 * K63 * x3 + x6 * K64 * x4 + x6 * K65 * x5 + x6 * K66 * x6).
Proof.
  intros.
  exact (v0035_ngq_step04_trace_36_term_expansion_general
           (1 / 2) x1 x2 x3 x4 x5 x6
           K11 K12 K13 K14 K15 K16
           K21 K22 K23 K24 K25 K26
           K31 K32 K33 K34 K35 K36
           K41 K42 K43 K44 K45 K46
           K51 K52 K53 K54 K55 K56
           K61 K62 K63 K64 K65 K66).
Qed.
