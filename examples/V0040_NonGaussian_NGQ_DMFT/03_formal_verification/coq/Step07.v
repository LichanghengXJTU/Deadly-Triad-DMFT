From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Record Mat2V0040 := mkMat2V0040 {
  m00V0040 : R;
  m01V0040 : R;
  m10V0040 : R;
  m11V0040 : R
}.

Definition KphiV0040 (k11 k12 k21 k22 : R) : Mat2V0040 :=
  mkMat2V0040 k11 k12 k21 k22.

Definition CwMatV0040 (c11 c12 c21 c22 : R) : Mat2V0040 :=
  mkMat2V0040 c11 c12 c21 c22.

Definition mulMat2V0040 (A B : Mat2V0040) : Mat2V0040 :=
  mkMat2V0040
    (m00V0040 A * m00V0040 B + m01V0040 A * m10V0040 B)
    (m00V0040 A * m01V0040 B + m01V0040 A * m11V0040 B)
    (m10V0040 A * m00V0040 B + m11V0040 A * m10V0040 B)
    (m10V0040 A * m01V0040 B + m11V0040 A * m11V0040 B).

Theorem v0040_ngq_step07_kernel_span_projection :
  forall (Z G J k11 k12 k21 k22 c11 c12 c21 c22 : R),
    Z = G * J ->
    (Z - G * J = 0) /\
    ((1 / 2 - 1 + 1 / 2) * (J * G * J) = 0) /\
    (m00V0040
       (mulMat2V0040
          (KphiV0040 k11 k12 k21 k22)
          (CwMatV0040 c11 c12 c21 c22)) =
     k11 * c11 + k12 * c21) /\
    (m01V0040
       (mulMat2V0040
          (KphiV0040 k11 k12 k21 k22)
          (CwMatV0040 c11 c12 c21 c22)) =
     k11 * c12 + k12 * c22) /\
    (m10V0040
       (mulMat2V0040
          (KphiV0040 k11 k12 k21 k22)
          (CwMatV0040 c11 c12 c21 c22)) =
     k21 * c11 + k22 * c21) /\
    (m11V0040
       (mulMat2V0040
          (KphiV0040 k11 k12 k21 k22)
          (CwMatV0040 c11 c12 c21 c22)) =
     k21 * c12 + k22 * c22).
Proof.
  intros Z G J k11 k12 k21 k22 c11 c12 c21 c22 HZ.
  split.
  - rewrite HZ. ring.
  - split.
    + replace (1 / 2 - 1 + 1 / 2) with 0 by (field; lra).
      ring.
    + split.
      * unfold mulMat2V0040, KphiV0040, CwMatV0040.
        simpl. ring.
      * split.
        -- unfold mulMat2V0040, KphiV0040, CwMatV0040.
           simpl. ring.
        -- split.
           ++ unfold mulMat2V0040, KphiV0040, CwMatV0040.
              simpl. ring.
           ++ unfold mulMat2V0040, KphiV0040, CwMatV0040.
              simpl. ring.
Qed.
