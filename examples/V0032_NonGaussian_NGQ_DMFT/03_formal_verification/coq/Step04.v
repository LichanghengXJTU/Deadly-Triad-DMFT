From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0032_ngq_step04_trace_36_term_expansion :
  forall (SkinNGQ j1 j2 j3 j4 j5 j6 : R)
         (K11 K12 K13 K14 K15 K16
          K21 K22 K23 K24 K25 K26
          K31 K32 K33 K34 K35 K36
          K41 K42 K43 K44 K45 K46
          K51 K52 K53 K54 K55 K56
          K61 K62 K63 K64 K65 K66 : R),
    SkinNGQ + (1 / 2) * (
      j1 * (K11 * j1 + K12 * j2 + K13 * j3 + K14 * j4 + K15 * j5 + K16 * j6) +
      j2 * (K21 * j1 + K22 * j2 + K23 * j3 + K24 * j4 + K25 * j5 + K26 * j6) +
      j3 * (K31 * j1 + K32 * j2 + K33 * j3 + K34 * j4 + K35 * j5 + K36 * j6) +
      j4 * (K41 * j1 + K42 * j2 + K43 * j3 + K44 * j4 + K45 * j5 + K46 * j6) +
      j5 * (K51 * j1 + K52 * j2 + K53 * j3 + K54 * j4 + K55 * j5 + K56 * j6) +
      j6 * (K61 * j1 + K62 * j2 + K63 * j3 + K64 * j4 + K65 * j5 + K66 * j6)
    ) =
    SkinNGQ + (1 / 2) * (
      j1 * (K11 * j1) + j1 * (K12 * j2) + j1 * (K13 * j3) + j1 * (K14 * j4) + j1 * (K15 * j5) + j1 * (K16 * j6) +
      j2 * (K21 * j1) + j2 * (K22 * j2) + j2 * (K23 * j3) + j2 * (K24 * j4) + j2 * (K25 * j5) + j2 * (K26 * j6) +
      j3 * (K31 * j1) + j3 * (K32 * j2) + j3 * (K33 * j3) + j3 * (K34 * j4) + j3 * (K35 * j5) + j3 * (K36 * j6) +
      j4 * (K41 * j1) + j4 * (K42 * j2) + j4 * (K43 * j3) + j4 * (K44 * j4) + j4 * (K45 * j5) + j4 * (K46 * j6) +
      j5 * (K51 * j1) + j5 * (K52 * j2) + j5 * (K53 * j3) + j5 * (K54 * j4) + j5 * (K55 * j5) + j5 * (K56 * j6) +
      j6 * (K61 * j1) + j6 * (K62 * j2) + j6 * (K63 * j3) + j6 * (K64 * j4) + j6 * (K65 * j5) + j6 * (K66 * j6)
    ).
Proof.
  intros SkinNGQ j1 j2 j3 j4 j5 j6
         K11 K12 K13 K14 K15 K16
         K21 K22 K23 K24 K25 K26
         K31 K32 K33 K34 K35 K36
         K41 K42 K43 K44 K45 K46
         K51 K52 K53 K54 K55 K56
         K61 K62 K63 K64 K65 K66.
  assert (Hcore :
      j1 * (K11 * j1 + K12 * j2 + K13 * j3 + K14 * j4 + K15 * j5 + K16 * j6) +
      j2 * (K21 * j1 + K22 * j2 + K23 * j3 + K24 * j4 + K25 * j5 + K26 * j6) +
      j3 * (K31 * j1 + K32 * j2 + K33 * j3 + K34 * j4 + K35 * j5 + K36 * j6) +
      j4 * (K41 * j1 + K42 * j2 + K43 * j3 + K44 * j4 + K45 * j5 + K46 * j6) +
      j5 * (K51 * j1 + K52 * j2 + K53 * j3 + K54 * j4 + K55 * j5 + K56 * j6) +
      j6 * (K61 * j1 + K62 * j2 + K63 * j3 + K64 * j4 + K65 * j5 + K66 * j6)
      =
      j1 * (K11 * j1) + j1 * (K12 * j2) + j1 * (K13 * j3) + j1 * (K14 * j4) + j1 * (K15 * j5) + j1 * (K16 * j6) +
      j2 * (K21 * j1) + j2 * (K22 * j2) + j2 * (K23 * j3) + j2 * (K24 * j4) + j2 * (K25 * j5) + j2 * (K26 * j6) +
      j3 * (K31 * j1) + j3 * (K32 * j2) + j3 * (K33 * j3) + j3 * (K34 * j4) + j3 * (K35 * j5) + j3 * (K36 * j6) +
      j4 * (K41 * j1) + j4 * (K42 * j2) + j4 * (K43 * j3) + j4 * (K44 * j4) + j4 * (K45 * j5) + j4 * (K46 * j6) +
      j5 * (K51 * j1) + j5 * (K52 * j2) + j5 * (K53 * j3) + j5 * (K54 * j4) + j5 * (K55 * j5) + j5 * (K56 * j6) +
      j6 * (K61 * j1) + j6 * (K62 * j2) + j6 * (K63 * j3) + j6 * (K64 * j4) + j6 * (K65 * j5) + j6 * (K66 * j6)
    ) by ring.
  rewrite Hcore.
  reflexivity.
Qed.
