From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Record V34Mat2x2 : Type := {
  v34_m22_11 : R;
  v34_m22_12 : R;
  v34_m22_21 : R;
  v34_m22_22 : R
}.

Record V34Mat2x3 : Type := {
  v34_m23_11 : R;
  v34_m23_12 : R;
  v34_m23_13 : R;
  v34_m23_21 : R;
  v34_m23_22 : R;
  v34_m23_23 : R
}.

Record V34Mat3x3 : Type := {
  v34_m33_11 : R;
  v34_m33_12 : R;
  v34_m33_13 : R;
  v34_m33_21 : R;
  v34_m33_22 : R;
  v34_m33_23 : R;
  v34_m33_31 : R;
  v34_m33_32 : R;
  v34_m33_33 : R
}.

Definition v34_mul22_23 (A : V34Mat2x2) (B : V34Mat2x3) : V34Mat2x3 :=
  {| v34_m23_11 := v34_m22_11 A * v34_m23_11 B + v34_m22_12 A * v34_m23_21 B;
     v34_m23_12 := v34_m22_11 A * v34_m23_12 B + v34_m22_12 A * v34_m23_22 B;
     v34_m23_13 := v34_m22_11 A * v34_m23_13 B + v34_m22_12 A * v34_m23_23 B;
     v34_m23_21 := v34_m22_21 A * v34_m23_11 B + v34_m22_22 A * v34_m23_21 B;
     v34_m23_22 := v34_m22_21 A * v34_m23_12 B + v34_m22_22 A * v34_m23_22 B;
     v34_m23_23 := v34_m22_21 A * v34_m23_13 B + v34_m22_22 A * v34_m23_23 B |}.

Definition v34_mul23_33 (A : V34Mat2x3) (B : V34Mat3x3) : V34Mat2x3 :=
  {| v34_m23_11 := v34_m23_11 A * v34_m33_11 B + v34_m23_12 A * v34_m33_21 B + v34_m23_13 A * v34_m33_31 B;
     v34_m23_12 := v34_m23_11 A * v34_m33_12 B + v34_m23_12 A * v34_m33_22 B + v34_m23_13 A * v34_m33_32 B;
     v34_m23_13 := v34_m23_11 A * v34_m33_13 B + v34_m23_12 A * v34_m33_23 B + v34_m23_13 A * v34_m33_33 B;
     v34_m23_21 := v34_m23_21 A * v34_m33_11 B + v34_m23_22 A * v34_m33_21 B + v34_m23_23 A * v34_m33_31 B;
     v34_m23_22 := v34_m23_21 A * v34_m33_12 B + v34_m23_22 A * v34_m33_22 B + v34_m23_23 A * v34_m33_32 B;
     v34_m23_23 := v34_m23_21 A * v34_m33_13 B + v34_m23_22 A * v34_m33_23 B + v34_m23_23 A * v34_m33_33 B |}.

Definition v34_mul23_32 (A : V34Mat2x3) (B : V34Mat2x3) : V34Mat2x2 :=
  {| v34_m22_11 := v34_m23_11 A * v34_m23_11 B + v34_m23_12 A * v34_m23_12 B + v34_m23_13 A * v34_m23_13 B;
     v34_m22_12 := v34_m23_11 A * v34_m23_21 B + v34_m23_12 A * v34_m23_22 B + v34_m23_13 A * v34_m23_23 B;
     v34_m22_21 := v34_m23_21 A * v34_m23_11 B + v34_m23_22 A * v34_m23_12 B + v34_m23_23 A * v34_m23_13 B;
     v34_m22_22 := v34_m23_21 A * v34_m23_21 B + v34_m23_22 A * v34_m23_22 B + v34_m23_23 A * v34_m23_23 B |}.

Definition v34_mul22_22 (A : V34Mat2x2) (B : V34Mat2x2) : V34Mat2x2 :=
  {| v34_m22_11 := v34_m22_11 A * v34_m22_11 B + v34_m22_12 A * v34_m22_21 B;
     v34_m22_12 := v34_m22_11 A * v34_m22_12 B + v34_m22_12 A * v34_m22_22 B;
     v34_m22_21 := v34_m22_21 A * v34_m22_11 B + v34_m22_22 A * v34_m22_21 B;
     v34_m22_22 := v34_m22_21 A * v34_m22_12 B + v34_m22_22 A * v34_m22_22 B |}.

Definition v34_trace2 (A : V34Mat2x2) : R :=
  v34_m22_11 A + v34_m22_22 A.

Definition v34_frob (A B : V34Mat2x3) : R :=
  v34_m23_11 A * v34_m23_11 B + v34_m23_12 A * v34_m23_12 B + v34_m23_13 A * v34_m23_13 B +
  v34_m23_21 A * v34_m23_21 B + v34_m23_22 A * v34_m23_22 B + v34_m23_23 A * v34_m23_23 B.

Theorem v0034_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (ew1 ew2 ew3 : R)
         (Kphi : V34Mat2x2) (M1 : V34Mat2x3)
         (Kpsi : V34Mat3x3) (M2 : V34Mat2x3),
    ew1 + ew2 + ew3 <> 0 ->
    (ew1 / (ew1 + ew2 + ew3) +
     ew2 / (ew1 + ew2 + ew3) +
     ew3 / (ew1 + ew2 + ew3) = 1) /\
    (v34_frob (v34_mul22_23 Kphi (v34_mul23_33 M1 Kpsi)) M2 =
     v34_trace2 (v34_mul22_22 Kphi
       (v34_mul23_32 (v34_mul23_33 M1 Kpsi) M2))).
Proof.
  intros ew1 ew2 ew3 Kphi M1 Kpsi M2 Hsum.
  split.
  - field; try exact Hsum; lra.
  - unfold v34_frob, v34_trace2, v34_mul22_23, v34_mul23_33,
      v34_mul23_32, v34_mul22_22.
    simpl.
    ring.
Qed.
