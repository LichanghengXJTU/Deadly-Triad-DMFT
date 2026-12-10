From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record Mat2 := mkMat2 {
  m11 : R;
  m12 : R;
  m21 : R;
  m22 : R
}.

Definition add2 (X Y : Mat2) : Mat2 :=
  mkMat2 (m11 X + m11 Y) (m12 X + m12 Y)
         (m21 X + m21 Y) (m22 X + m22 Y).

Definition sub2 (X Y : Mat2) : Mat2 :=
  mkMat2 (m11 X - m11 Y) (m12 X - m12 Y)
         (m21 X - m21 Y) (m22 X - m22 Y).

Definition scale2 (c : R) (X : Mat2) : Mat2 :=
  mkMat2 (c * m11 X) (c * m12 X) (c * m21 X) (c * m22 X).

Definition mul2 (X Y : Mat2) : Mat2 :=
  mkMat2 (m11 X * m11 Y + m12 X * m21 Y)
         (m11 X * m12 Y + m12 X * m22 Y)
         (m21 X * m11 Y + m22 X * m21 Y)
         (m21 X * m12 Y + m22 X * m22 Y).

Definition transpose2 (X : Mat2) : Mat2 :=
  mkMat2 (m11 X) (m21 X) (m12 X) (m22 X).

Definition id2 : Mat2 := mkMat2 1 0 0 1.

Definition outer2 (b1 b2 : R) : Mat2 :=
  mkMat2 (b1 * b1) (b1 * b2) (b2 * b1) (b2 * b2).

Definition P_next_A (P A Q : Mat2) (b1 b2 B : R) : Mat2 :=
  add2 (add2 (add2 P (mul2 P (transpose2 A))) (mul2 A P))
       (add2 (scale2 (1 / B) (sub2 Q (outer2 b1 b2)))
             (scale2 ((B - 1) / B)
                     (mul2 (mul2 A P) (transpose2 A)))).

Definition P_next_B (P A Q : Mat2) (b1 b2 B : R) : Mat2 :=
  add2 (mul2 (mul2 (add2 id2 A) P) (transpose2 (add2 id2 A)))
       (scale2 (1 / B)
               (sub2 (sub2 Q (outer2 b1 b2))
                     (mul2 (mul2 A P) (transpose2 A)))).

Definition P_online (P A Q : Mat2) (b1 b2 : R) : Mat2 :=
  add2 (add2 (add2 P (mul2 P (transpose2 A))) (mul2 A P))
       (sub2 Q (outer2 b1 b2)).

Definition trace2 (X : Mat2) : R := m11 X + m22 X.

Definition frob_inner2 (X Y : Mat2) : R :=
  trace2 (mul2 X (transpose2 Y)).

Definition gramP (f1 f2 g1 g2 v : R) : Mat2 :=
  mkMat2 (f1 * v * g1) (f1 * v * g2)
         (f2 * v * g1) (f2 * v * g2).

Definition gram_rhs (f1 f2 g1 g2 v : R) : R :=
  (f1 * f1 + f2 * f2) * v * ((g1 * g1 + g2 * g2) * v).

Lemma Mat2_ext : forall X Y : Mat2,
  m11 X = m11 Y -> m12 X = m12 Y ->
  m21 X = m21 Y -> m22 X = m22 Y -> X = Y.
Proof.
  intros X Y H11 H12 H21 H22.
  destruct X as [x11 x12 x21 x22].
  destruct Y as [y11 y12 y21 y22].
  simpl in H11, H12, H21, H22.
  rewrite H11, H12, H21, H22.
  reflexivity.
Qed.

Lemma pnext_forms_equiv :
  forall (P A Q : Mat2) (b1 b2 B : R),
    B <> 0 ->
    P_next_A P A Q b1 b2 B = P_next_B P A Q b1 b2 B.
Proof.
  intros P A Q b1 b2 B HB.
  apply Mat2_ext;
  unfold P_next_A, P_next_B, add2, sub2, scale2, mul2, transpose2, id2, outer2;
  destruct P as [p11 p12 p21 p22];
  destruct A as [a11 a12 a21 a22];
  destruct Q as [q11 q12 q21 q22];
  simpl;
  field; lra.
Qed.

Lemma pnext_B_symmetric :
  forall (P A Q : Mat2) (b1 b2 B : R),
    B <> 0 ->
    m12 P = m21 P ->
    m12 Q = m21 Q ->
    transpose2 (P_next_B P A Q b1 b2 B) = P_next_B P A Q b1 b2 B.
Proof.
  intros P A Q b1 b2 B HB HP HQ.
  apply Mat2_ext;
  unfold P_next_B, add2, sub2, scale2, mul2, transpose2, id2, outer2;
  destruct P as [p11 p12 p21 p22];
  destruct A as [a11 a12 a21 a22];
  destruct Q as [q11 q12 q21 q22];
  simpl in *;
  subst p21;
  subst q21;
  field; lra.
Qed.

Lemma pnext_B_one_reduction :
  forall (P A Q : Mat2) (b1 b2 : R),
    P_next_B P A Q b1 b2 1 = P_online P A Q b1 b2.
Proof.
  intros P A Q b1 b2.
  apply Mat2_ext;
  unfold P_next_B, P_online, add2, sub2, scale2, mul2, transpose2, id2, outer2;
  destruct P as [p11 p12 p21 p22];
  destruct A as [a11 a12 a21 a22];
  destruct Q as [q11 q12 q21 q22];
  simpl;
  field; lra.
Qed.

Lemma total_covariance_law :
  forall p0 p1 m0 m1 W0 W1 cbar : R,
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
    p1 * (W1 + (m1 - cbar) * (m1 - cbar)) =
    p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) - cbar * cbar.
Proof.
  intros p0 p1 m0 m1 W0 W1 cbar Hsum Hc.
  subst cbar.
  replace p1 with (1 - p0) in * by lra.
  ring.
Qed.

Lemma gram_frobenius_isometry :
  forall f1 f2 g1 g2 v : R,
    frob_inner2 (gramP f1 f2 g1 g2 v) (gramP f1 f2 g1 g2 v) =
    gram_rhs f1 f2 g1 g2 v.
Proof.
  intros f1 f2 g1 g2 v.
  unfold frob_inner2, trace2, gramP, gram_rhs, mul2, transpose2.
  simpl.
  ring.
Qed.

Theorem v0015_step10_closed_macro_evolution_and_symmetry :
  forall (P A Q : Mat2) (b1 b2 B : R)
         (p0 p1 m0 m1 W0 W1 cbar : R)
         (f1 f2 g1 g2 v : R),
    B <> 0 ->
    m12 P = m21 P ->
    m12 Q = m21 Q ->
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    (P_next_A P A Q b1 b2 B = P_next_B P A Q b1 b2 B) /\
    (transpose2 (P_next_B P A Q b1 b2 B) =
     P_next_B P A Q b1 b2 B) /\
    (P_next_B P A Q b1 b2 1 = P_online P A Q b1 b2) /\
    (p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
     p1 * (W1 + (m1 - cbar) * (m1 - cbar)) =
     p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) - cbar * cbar) /\
    (frob_inner2 (gramP f1 f2 g1 g2 v) (gramP f1 f2 g1 g2 v) =
     gram_rhs f1 f2 g1 g2 v).
Proof.
  intros P A Q b1 b2 B p0 p1 m0 m1 W0 W1 cbar f1 f2 g1 g2 v
         HB HP HQ Hsum Hc.
  repeat split.
  - apply pnext_forms_equiv. exact HB.
  - apply pnext_B_symmetric; assumption.
  - apply pnext_B_one_reduction.
  - apply total_covariance_law; assumption.
  - apply gram_frobenius_isometry.
Qed.
