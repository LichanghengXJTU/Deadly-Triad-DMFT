From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition v38_pnext1_11
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  p11 + (a11 * p11 + a12 * p21) + (p11 * a11 + p12 * a12)
  + ((1 / Bc) * (q11 - b1 * b1)
     + ((Bc - 1) / Bc)
       * (a11 * (a11 * p11 + a12 * p21) + a12 * (a11 * p12 + a12 * p22))).

Definition v38_pnext1_12
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  p12 + (a11 * p12 + a12 * p22) + (p11 * a21 + p12 * a22)
  + ((1 / Bc) * (q12 - b1 * b2)
     + ((Bc - 1) / Bc)
       * ((a11 * p11 + a12 * p21) * a21
          + (a11 * p12 + a12 * p22) * a22)).

Definition v38_pnext1_21
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  p21 + (a21 * p11 + a22 * p21) + (p21 * a11 + p22 * a12)
  + ((1 / Bc) * (q21 - b2 * b1)
     + ((Bc - 1) / Bc)
       * ((a21 * p11 + a22 * p21) * a11
          + (a21 * p12 + a22 * p22) * a12)).

Definition v38_pnext1_22
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  p22 + (a21 * p12 + a22 * p22) + (p21 * a21 + p22 * a22)
  + ((1 / Bc) * (q22 - b2 * b2)
     + ((Bc - 1) / Bc)
       * ((a21 * p11 + a22 * p21) * a21
          + (a21 * p12 + a22 * p22) * a22)).

Definition v38_pnext2_11
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  ((1 + a11) * p11 + a12 * p21) * (1 + a11)
  + ((1 + a11) * p12 + a12 * p22) * a12
  + (1 / Bc) * ((q11 - b1 * b1)
     - (a11 * (a11 * p11 + a12 * p21)
        + a12 * (a11 * p12 + a12 * p22))).

Definition v38_pnext2_12
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  ((1 + a11) * p11 + a12 * p21) * a21
  + ((1 + a11) * p12 + a12 * p22) * (1 + a22)
  + (1 / Bc) * ((q12 - b1 * b2)
     - ((a11 * p11 + a12 * p21) * a21
        + (a11 * p12 + a12 * p22) * a22)).

Definition v38_pnext2_21
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  (a21 * p11 + (1 + a22) * p21) * (1 + a11)
  + (a21 * p12 + (1 + a22) * p22) * a12
  + (1 / Bc) * ((q21 - b2 * b1)
     - ((a21 * p11 + a22 * p21) * a11
        + (a21 * p12 + a22 * p22) * a12)).

Definition v38_pnext2_22
  (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2 : R) : R :=
  (a21 * p11 + (1 + a22) * p21) * a21
  + (a21 * p12 + (1 + a22) * p22) * (1 + a22)
  + (1 / Bc) * ((q22 - b2 * b2)
     - ((a21 * p11 + a22 * p21) * a21
        + (a21 * p12 + a22 * p22) * a22)).

Definition v38_m11
  (a11 a12 a21 a22 b11 b12 b21 b22 : R) : R :=
  a11 * b11 + a12 * b21.

Definition v38_m12
  (a11 a12 a21 a22 b11 b12 b21 b22 : R) : R :=
  a11 * b12 + a12 * b22.

Definition v38_m21
  (a11 a12 a21 a22 b11 b12 b21 b22 : R) : R :=
  a21 * b11 + a22 * b21.

Definition v38_m22
  (a11 a12 a21 a22 b11 b12 b21 b22 : R) : R :=
  a21 * b12 + a22 * b22.

Definition v38_t11
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_m11 f11 f21 f12 f22 v11 v12 v21 v22.

Definition v38_t12
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_m12 f11 f21 f12 f22 v11 v12 v21 v22.

Definition v38_t21
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_m21 f11 f21 f12 f22 v11 v12 v21 v22.

Definition v38_t22
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_m22 f11 f21 f12 f22 v11 v12 v21 v22.

Definition v38_c11
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_m11
    (v38_t11 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t12 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t21 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t22 f11 f12 f21 f22 v11 v12 v21 v22)
    s11 s12 s21 s22.

Definition v38_c12
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_m12
    (v38_t11 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t12 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t21 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t22 f11 f12 f21 f22 v11 v12 v21 v22)
    s11 s12 s21 s22.

Definition v38_c21
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_m21
    (v38_t11 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t12 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t21 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t22 f11 f12 f21 f22 v11 v12 v21 v22)
    s11 s12 s21 s22.

Definition v38_c22
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_m22
    (v38_t11 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t12 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t21 f11 f12 f21 f22 v11 v12 v21 v22)
    (v38_t22 f11 f12 f21 f22 v11 v12 v21 v22)
    s11 s12 s21 s22.

Definition v38_gram_lhs
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_c11 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
    * v38_c11 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
  + v38_c12 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
    * v38_c12 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
  + v38_c21 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
    * v38_c21 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
  + v38_c22 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
    * v38_c22 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22.

Definition v38_ff11 (f11 f12 f21 f22 : R) : R :=
  f11 * f11 + f12 * f12.

Definition v38_ff12 (f11 f12 f21 f22 : R) : R :=
  f11 * f21 + f12 * f22.

Definition v38_ff21 (f11 f12 f21 f22 : R) : R :=
  f21 * f11 + f22 * f12.

Definition v38_ff22 (f11 f12 f21 f22 : R) : R :=
  f21 * f21 + f22 * f22.

Definition v38_b11
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_ff11 f11 f12 f21 f22 * v11
  + v38_ff12 f11 f12 f21 f22 * v21.

Definition v38_b12
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_ff11 f11 f12 f21 f22 * v12
  + v38_ff12 f11 f12 f21 f22 * v22.

Definition v38_b21
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_ff21 f11 f12 f21 f22 * v11
  + v38_ff22 f11 f12 f21 f22 * v21.

Definition v38_b22
  (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  v38_ff21 f11 f12 f21 f22 * v12
  + v38_ff22 f11 f12 f21 f22 * v22.

Definition v38_cc11 (s11 s12 s21 s22 : R) : R :=
  s11 * s11 + s12 * s12.

Definition v38_cc12 (s11 s12 s21 s22 : R) : R :=
  s11 * s21 + s12 * s22.

Definition v38_cc21 (s11 s12 s21 s22 : R) : R :=
  s21 * s11 + s22 * s12.

Definition v38_cc22 (s11 s12 s21 s22 : R) : R :=
  s21 * s21 + s22 * s22.

Definition v38_d11
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_b11 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc11 s11 s12 s21 s22
  + v38_b12 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc21 s11 s12 s21 s22.

Definition v38_d12
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_b11 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc12 s11 s12 s21 s22
  + v38_b12 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc22 s11 s12 s21 s22.

Definition v38_d21
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_b21 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc11 s11 s12 s21 s22
  + v38_b22 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc21 s11 s12 s21 s22.

Definition v38_d22
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_b21 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc12 s11 s12 s21 s22
  + v38_b22 f11 f12 f21 f22 v11 v12 v21 v22
    * v38_cc22 s11 s12 s21 s22.

Definition v38_gram_rhs
  (f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R) : R :=
  v38_d11 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 * v11
  + v38_d12 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 * v12
  + v38_d21 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 * v21
  + v38_d22 f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 * v22.

Theorem v0038_step10_closed_macro_evolution_and_symmetry :
  forall
    (Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
     p0 p1 m0 m1 W0 W1
     f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22 : R),
    Bc <> 0 ->
    p0 + p1 = 1 ->
    p12 = p21 ->
    q12 = q21 ->
    and
      (and
        (v38_pnext1_11 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
         = v38_pnext2_11 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2)
        (and
          (v38_pnext1_12 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
           = v38_pnext2_12 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2)
          (and
            (v38_pnext1_21 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
             = v38_pnext2_21 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2)
            (v38_pnext1_22 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
             = v38_pnext2_22 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2)
          )
        )
      )
      (and
        (v38_pnext2_12 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
         = v38_pnext2_21 Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2)
        (and
          (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2)
           + p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
           = p0 * (W0 + m0 ^ 2)
             + p1 * (W1 + m1 ^ 2)
             - (p0 * m0 + p1 * m1) ^ 2)
          (v38_gram_lhs f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
           = v38_gram_rhs f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22)
        )
      ).
Proof.
  intros Bc p11 p12 p21 p22 q11 q12 q21 q22 a11 a12 a21 a22 b1 b2
         p0 p1 m0 m1 W0 W1
         f11 f12 f21 f22 v11 v12 v21 v22 s11 s12 s21 s22
         HB Hp HP HQ.
  split.
  - split.
    + unfold v38_pnext1_11, v38_pnext2_11.
      replace ((Bc - 1) / Bc) with (1 - 1 / Bc) by (field; exact HB).
      ring.
    + split.
      * unfold v38_pnext1_12, v38_pnext2_12.
        replace ((Bc - 1) / Bc) with (1 - 1 / Bc) by (field; exact HB).
        ring.
      * split.
        -- unfold v38_pnext1_21, v38_pnext2_21.
           replace ((Bc - 1) / Bc) with (1 - 1 / Bc) by (field; exact HB).
           ring.
        -- unfold v38_pnext1_22, v38_pnext2_22.
           replace ((Bc - 1) / Bc) with (1 - 1 / Bc) by (field; exact HB).
           ring.
  - split.
    + unfold v38_pnext2_12, v38_pnext2_21.
      rewrite HP.
      rewrite HQ.
      ring.
    + split.
      * replace p1 with (1 - p0) by lra.
        ring.
      * unfold v38_gram_lhs, v38_gram_rhs,
               v38_d11, v38_d12, v38_d21, v38_d22,
               v38_b11, v38_b12, v38_b21, v38_b22,
               v38_ff11, v38_ff12, v38_ff21, v38_ff22,
               v38_cc11, v38_cc12, v38_cc21, v38_cc22,
               v38_c11, v38_c12, v38_c21, v38_c22,
               v38_t11, v38_t12, v38_t21, v38_t22,
               v38_m11, v38_m12, v38_m21, v38_m22.
        ring.
Qed.
