From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record Mat2 : Type := mkMat2 {
  m11 : R;
  m12 : R;
  m21 : R;
  m22 : R
}.

Definition madd (X Y : Mat2) : Mat2 :=
  mkMat2 (m11 X + m11 Y) (m12 X + m12 Y)
         (m21 X + m21 Y) (m22 X + m22 Y).

Definition mmul (X Y : Mat2) : Mat2 :=
  mkMat2 (m11 X * m11 Y + m12 X * m21 Y)
         (m11 X * m12 Y + m12 X * m22 Y)
         (m21 X * m11 Y + m22 X * m21 Y)
         (m21 X * m12 Y + m22 X * m22 Y).

Definition mtrans (X : Mat2) : Mat2 :=
  mkMat2 (m11 X) (m21 X) (m12 X) (m22 X).

Definition mscale (c : R) (X : Mat2) : Mat2 :=
  mkMat2 (c * m11 X) (c * m12 X) (c * m21 X) (c * m22 X).

Definition msub (X Y : Mat2) : Mat2 :=
  madd X (mscale (-1) Y).

Definition mtrace (X : Mat2) : R :=
  m11 X + m22 X.

Definition mident : Mat2 :=
  mkMat2 1 0 0 1.

Definition mat_symmetric (X : Mat2) : Prop :=
  m12 X = m21 X.

Definition PnextOneM (P A Q Bb : Mat2) (B : R) : Mat2 :=
  madd (madd (madd P (mmul P (mtrans A))) (mmul A (mtrans P)))
       (madd (mscale (1 / B) (msub Q Bb))
             (mscale ((B - 1) / B) (mmul (mmul A P) (mtrans A)))).

Definition PnextTwoM (P A Q Bb : Mat2) (B : R) : Mat2 :=
  madd (mmul (mmul (madd mident A) P) (mtrans (madd mident A)))
       (mscale (1 / B)
               (msub (msub Q Bb) (mmul (mmul A P) (mtrans A)))).

Definition PonlineM (P A Q Bb : Mat2) : Mat2 :=
  madd (madd (madd P (mmul P (mtrans A))) (mmul A (mtrans P)))
       (msub Q Bb).

Definition cbar2 (p0 m0 m1 : R) : R :=
  p0 * m0 + (1 - p0) * m1.

Definition total_covariance_lhs (p0 m0 m1 W0 W1 : R) : R :=
  p0 * (W0 + (m0 - cbar2 p0 m0 m1) ^ 2) +
  (1 - p0) * (W1 + (m1 - cbar2 p0 m0 m1) ^ 2).

Definition total_covariance_rhs (p0 m0 m1 W0 W1 : R) : R :=
  p0 * (W0 + m0 ^ 2) + (1 - p0) * (W1 + m1 ^ 2) -
  (cbar2 p0 m0 m1) ^ 2.

Definition markov_bridge_lhs (p0 q0 q1 T00 T01 T10 T11 : R) : R :=
  q0 * (T00 * p0 + T10 * (1 - p0)) +
  q1 * (T01 * p0 + T11 * (1 - p0)).

Definition markov_bridge_rhs (p0 q0 q1 T00 T01 T10 T11 : R) : R :=
  (q0 * T00 + q1 * T01) * p0 +
  (q0 * T10 + q1 * T11) * (1 - p0).

Definition markov_total_lhs (p0 T00 T01 T10 T11 : R) : R :=
  (T00 * p0 + T10 * (1 - p0)) +
  (T01 * p0 + T11 * (1 - p0)).

Definition gram_macro_left (Phi V Psi : Mat2) : R :=
  mtrace
    (mmul
       (mmul (mmul (mtrans Phi) V) Psi)
       (mtrans (mmul (mmul (mtrans Phi) V) Psi))).

Definition gram_macro_right (Phi V Psi : Mat2) : R :=
  mtrace
    (mmul
       (mmul
          (mmul (mmul Phi (mtrans Phi)) V)
          (mmul Psi (mtrans Psi)))
       (mtrans V)).

Lemma mat2_ext : forall X Y : Mat2,
  m11 X = m11 Y ->
  m12 X = m12 Y ->
  m21 X = m21 Y ->
  m22 X = m22 Y ->
  X = Y.
Proof.
  intros X Y h11 h12 h21 h22.
  destruct X as [x11 x12 x21 x22].
  destruct Y as [y11 y12 y21 y22].
  simpl in *.
  subst.
  reflexivity.
Qed.

Lemma PnextOne_eq_PnextTwo :
  forall (P A Q Bb : Mat2) (B : R),
    B <> 0 ->
    mat_symmetric P ->
    PnextOneM P A Q Bb B = PnextTwoM P A Q Bb B.
Proof.
  intros P A Q Bb B HB HP.
  unfold mat_symmetric in HP.
  apply mat2_ext; unfold PnextOneM, PnextTwoM, madd, msub, mmul, mtrans, mscale, mident; simpl; repeat rewrite HP; field; try exact HB; lra.
Qed.

Lemma PnextTwo_symmetric :
  forall (P A Q Bb : Mat2) (B : R),
    B <> 0 ->
    mat_symmetric P ->
    mat_symmetric Q ->
    mat_symmetric Bb ->
    mtrans (PnextTwoM P A Q Bb B) = PnextTwoM P A Q Bb B.
Proof.
  intros P A Q Bb B HB HP HQ HBb.
  unfold mat_symmetric in HP, HQ, HBb.
  apply mat2_ext; unfold PnextTwoM, madd, msub, mmul, mtrans, mscale, mident; simpl; repeat rewrite HP; repeat rewrite HQ; repeat rewrite HBb; field; try exact HB; lra.
Qed.

Lemma PnextTwo_at_one_eq_Ponline :
  forall (P A Q Bb : Mat2),
    mat_symmetric P ->
    PnextTwoM P A Q Bb 1 = PonlineM P A Q Bb.
Proof.
  intros P A Q Bb HP.
  unfold mat_symmetric in HP.
  apply mat2_ext; unfold PnextTwoM, PonlineM, madd, msub, mmul, mtrans, mscale, mident; simpl; repeat rewrite HP; field; lra.
Qed.

Lemma total_covariance_law :
  forall (p0 m0 m1 W0 W1 : R),
    total_covariance_lhs p0 m0 m1 W0 W1 =
    total_covariance_rhs p0 m0 m1 W0 W1.
Proof.
  intros p0 m0 m1 W0 W1.
  unfold total_covariance_lhs, total_covariance_rhs, cbar2.
  ring.
Qed.

Lemma markov_bridge_identity :
  forall (p0 q0 q1 T00 T01 T10 T11 : R),
    markov_bridge_lhs p0 q0 q1 T00 T01 T10 T11 =
    markov_bridge_rhs p0 q0 q1 T00 T01 T10 T11.
Proof.
  intros p0 q0 q1 T00 T01 T10 T11.
  unfold markov_bridge_lhs, markov_bridge_rhs.
  ring.
Qed.

Lemma markov_total_probability :
  forall (p0 T00 T01 T10 T11 : R),
    T00 + T01 = 1 ->
    T10 + T11 = 1 ->
    markov_total_lhs p0 T00 T01 T10 T11 = 1.
Proof.
  intros p0 T00 T01 T10 T11 H0 H1.
  unfold markov_total_lhs.
  replace T01 with (1 - T00) by lra.
  replace T11 with (1 - T10) by lra.
  ring.
Qed.

Lemma gram_frobenius_isometry_2x2 :
  forall (Phi V Psi : Mat2),
    gram_macro_left Phi V Psi = gram_macro_right Phi V Psi.
Proof.
  intros Phi V Psi.
  unfold gram_macro_left, gram_macro_right, mtrace, mmul, mtrans.
  simpl.
  ring.
Qed.

Theorem v0027_step10_closed_macro_evolution_and_symmetry :
  forall (P A Q Bb Phi Psi V : Mat2)
         (B p0 m0 m1 W0 W1 q0 q1 T00 T01 T10 T11 : R),
    B <> 0 ->
    mat_symmetric P ->
    mat_symmetric Q ->
    mat_symmetric Bb ->
    T00 + T01 = 1 ->
    T10 + T11 = 1 ->
    PnextOneM P A Q Bb B = PnextTwoM P A Q Bb B /\
    mtrans (PnextTwoM P A Q Bb B) = PnextTwoM P A Q Bb B /\
    PnextTwoM P A Q Bb 1 = PonlineM P A Q Bb /\
    total_covariance_lhs p0 m0 m1 W0 W1 =
      total_covariance_rhs p0 m0 m1 W0 W1 /\
    markov_bridge_lhs p0 q0 q1 T00 T01 T10 T11 =
      markov_bridge_rhs p0 q0 q1 T00 T01 T10 T11 /\
    markov_total_lhs p0 T00 T01 T10 T11 = 1 /\
    gram_macro_left Phi V Psi = gram_macro_right Phi V Psi.
Proof.
  intros P A Q Bb Phi Psi V B p0 m0 m1 W0 W1 q0 q1 T00 T01 T10 T11 HB HP HQ HBb HT0 HT1.
  repeat split.
  - exact (PnextOne_eq_PnextTwo P A Q Bb B HB HP).
  - exact (PnextTwo_symmetric P A Q Bb B HB HP HQ HBb).
  - exact (PnextTwo_at_one_eq_Ponline P A Q Bb HP).
  - exact (total_covariance_law p0 m0 m1 W0 W1).
  - exact (markov_bridge_identity p0 q0 q1 T00 T01 T10 T11).
  - exact (markov_total_probability p0 T00 T01 T10 T11 HT0 HT1).
  - exact (gram_frobenius_isometry_2x2 Phi V Psi).
Qed.
