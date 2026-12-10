From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record Vec2 := mkVec2 { vx : R; vy : R }.
Record Mat2 := mkMat2 { m11 : R; m12 : R; m21 : R; m22 : R }.

Definition vadd (u v : Vec2) : Vec2 :=
  mkVec2 (vx u + vx v) (vy u + vy v).

Definition vsub (u v : Vec2) : Vec2 :=
  mkVec2 (vx u - vx v) (vy u - vy v).

Definition vscale (c : R) (u : Vec2) : Vec2 :=
  mkVec2 (c * vx u) (c * vy u).

Definition outer (u v : Vec2) : Mat2 :=
  mkMat2 (vx u * vx v) (vx u * vy v) (vy u * vx v) (vy u * vy v).

Definition matadd (A B : Mat2) : Mat2 :=
  mkMat2 (m11 A + m11 B) (m12 A + m12 B)
         (m21 A + m21 B) (m22 A + m22 B).

Definition matscale (c : R) (A : Mat2) : Mat2 :=
  mkMat2 (c * m11 A) (c * m12 A) (c * m21 A) (c * m22 A).

Definition mattrans (A : Mat2) : Mat2 :=
  mkMat2 (m11 A) (m21 A) (m12 A) (m22 A).

Definition mean2 (q1 q2 : R) (u1 u2 : Vec2) : Vec2 :=
  vadd (vscale q1 u1) (vscale q2 u2).

Definition vbar2 (q1 q2 : R) (z1 z2 dz1 dz2 : Vec2) : Vec2 :=
  mean2 q1 q2 (vadd z1 dz1) (vadd z2 dz2).

Definition directCov2 (q1 q2 : R) (z1 z2 dz1 dz2 : Vec2) : Mat2 :=
  matadd
    (matscale q1
       (outer (vsub (vadd z1 dz1) (vbar2 q1 q2 z1 z2 dz1 dz2))
              (vsub (vadd z1 dz1) (vbar2 q1 q2 z1 z2 dz1 dz2))))
    (matscale q2
       (outer (vsub (vadd z2 dz2) (vbar2 q1 q2 z1 z2 dz1 dz2))
              (vsub (vadd z2 dz2) (vbar2 q1 q2 z1 z2 dz1 dz2)))).

Definition covZZ2 (q1 q2 : R) (z1 z2 : Vec2) : Mat2 :=
  matadd
    (matscale q1
       (outer (vsub z1 (mean2 q1 q2 z1 z2))
              (vsub z1 (mean2 q1 q2 z1 z2))))
    (matscale q2
       (outer (vsub z2 (mean2 q1 q2 z1 z2))
              (vsub z2 (mean2 q1 q2 z1 z2)))).

Definition covDD2 (q1 q2 : R) (dz1 dz2 : Vec2) : Mat2 :=
  matadd
    (matscale q1
       (outer (vsub dz1 (mean2 q1 q2 dz1 dz2))
              (vsub dz1 (mean2 q1 q2 dz1 dz2))))
    (matscale q2
       (outer (vsub dz2 (mean2 q1 q2 dz1 dz2))
              (vsub dz2 (mean2 q1 q2 dz1 dz2)))).

Definition cross2 (q1 q2 : R) (z1 z2 dz1 dz2 : Vec2) : Mat2 :=
  matadd
    (matscale q1
       (outer (vsub z1 (mean2 q1 q2 z1 z2))
              (vsub dz1 (mean2 q1 q2 dz1 dz2))))
    (matscale q2
       (outer (vsub z2 (mean2 q1 q2 z1 z2))
              (vsub dz2 (mean2 q1 q2 dz1 dz2)))).

Definition expandedCov2 (q1 q2 : R) (z1 z2 dz1 dz2 : Vec2) : Mat2 :=
  matadd
    (matadd (covZZ2 q1 q2 z1 z2) (cross2 q1 q2 z1 z2 dz1 dz2))
    (matadd (mattrans (cross2 q1 q2 z1 z2 dz1 dz2))
            (covDD2 q1 q2 dz1 dz2)).

Lemma Mat2_eq_intro : forall a b c d e f g h : R,
  a = e -> b = f -> c = g -> d = h ->
  mkMat2 a b c d = mkMat2 e f g h.
Proof.
  intros a b c d e f g h H1 H2 H3 H4.
  rewrite H1, H2, H3, H4.
  reflexivity.
Qed.

Theorem v0035_ngq_step10_frechet_covariance_evolution :
  forall (q1 q2 : R) (z1 z2 dz1 dz2 : Vec2),
    directCov2 q1 q2 z1 z2 dz1 dz2 =
    expandedCov2 q1 q2 z1 z2 dz1 dz2.
Proof.
  intros q1 q2 z1 z2 dz1 dz2.
  destruct z1 as [z1x z1y].
  destruct z2 as [z2x z2y].
  destruct dz1 as [dz1x dz1y].
  destruct dz2 as [dz2x dz2y].
  unfold directCov2, expandedCov2, covZZ2, covDD2, cross2,
         matadd, matscale, mattrans, outer, vbar2, mean2,
         vsub, vadd, vscale.
  cbn.
  apply Mat2_eq_intro; ring.
Qed.
