From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record V14Mat := V14mk {
  V14m11 : R;
  V14m12 : R;
  V14m21 : R;
  V14m22 : R
}.

Definition V14transpose (M : V14Mat) : V14Mat :=
  V14mk (V14m11 M) (V14m21 M) (V14m12 M) (V14m22 M).

Definition V14Add (A B : V14Mat) : V14Mat :=
  V14mk (V14m11 A + V14m11 B)
        (V14m12 A + V14m12 B)
        (V14m21 A + V14m21 B)
        (V14m22 A + V14m22 B).

Definition V14Sub (A B : V14Mat) : V14Mat :=
  V14mk (V14m11 A - V14m11 B)
        (V14m12 A - V14m12 B)
        (V14m21 A - V14m21 B)
        (V14m22 A - V14m22 B).

Definition V14Scale (c : R) (A : V14Mat) : V14Mat :=
  V14mk (c * V14m11 A) (c * V14m12 A)
        (c * V14m21 A) (c * V14m22 A).

Definition V14Mul (A B : V14Mat) : V14Mat :=
  V14mk (V14m11 A * V14m11 B + V14m12 A * V14m21 B)
        (V14m11 A * V14m12 B + V14m12 A * V14m22 B)
        (V14m21 A * V14m11 B + V14m22 A * V14m21 B)
        (V14m21 A * V14m12 B + V14m22 A * V14m22 B).

Definition V14trace (A : V14Mat) : R := V14m11 A + V14m22 A.
Definition V14frob (A : V14Mat) : R := V14trace (V14Mul A (V14transpose A)).
Definition V14id : V14Mat := V14mk 1 0 0 1.

Definition V14outer2 (x y : R) : V14Mat :=
  V14mk (x * x) (x * y) (y * x) (y * y).

Definition V14Pnext1 (B : R) (P A Q bb : V14Mat) : V14Mat :=
  V14Add
    (V14Add
      (V14Add P (V14Add (V14Mul A P) (V14transpose (V14Mul A P))))
      (V14Scale (1 / B) (V14Sub Q bb)))
    (V14Scale ((B - 1) / B) (V14Mul (V14Mul A P) (V14transpose A))).

Definition V14Pnext2 (B : R) (P A Q bb : V14Mat) : V14Mat :=
  V14Add
    (V14Mul (V14Mul (V14Add V14id A) P) (V14transpose (V14Add V14id A)))
    (V14Scale (1 / B) (V14Sub (V14Sub Q bb) (V14Mul (V14Mul A P) (V14transpose A)))).

Definition V14PlimitB1 (P A Q bb : V14Mat) : V14Mat :=
  V14Add
    (V14Add
      (V14Add P (V14Mul P (V14transpose A)))
      (V14Mul A P))
    (V14Sub Q bb).

Definition V14gram_lhs (Phi V Psi : V14Mat) : R :=
  V14frob (V14Mul (V14Mul (V14transpose Phi) V) Psi).

Definition V14gram_rhs (Phi V Psi : V14Mat) : R :=
  V14trace
    (V14Mul
      (V14Mul
        (V14Mul (V14Mul Phi (V14transpose Phi)) V)
        (V14Mul Psi (V14transpose Psi)))
      (V14transpose V)).

Lemma V14Mat_ext : forall A B : V14Mat,
  V14m11 A = V14m11 B ->
  V14m12 A = V14m12 B ->
  V14m21 A = V14m21 B ->
  V14m22 A = V14m22 B -> A = B.
Proof.
  intros A B H11 H12 H21 H22.
  destruct A as [a11 a12 a21 a22].
  destruct B as [b11 b12 b21 b22].
  simpl in *.
  subst.
  reflexivity.
Qed.

Lemma V14Pnext_equiv :
  forall B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2,
  B <> 0 ->
  V14Pnext1 B (V14mk p11 p12 p12 p22)
              (V14mk a11 a12 a21 a22)
              (V14mk q11 q12 q12 q22)
              (V14outer2 b1 b2) =
  V14Pnext2 B (V14mk p11 p12 p12 p22)
              (V14mk a11 a12 a21 a22)
              (V14mk q11 q12 q12 q22)
              (V14outer2 b1 b2).
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 HB.
  apply V14Mat_ext.
  all: unfold V14Pnext1, V14Pnext2, V14Add, V14Sub, V14Scale, V14Mul,
             V14transpose, V14id, V14outer2; cbn; field; try assumption; try lra; ring.
Qed.

Lemma V14Pnext2_symm :
  forall B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2,
  B <> 0 ->
  V14Pnext2 B (V14mk p11 p12 p12 p22)
              (V14mk a11 a12 a21 a22)
              (V14mk q11 q12 q12 q22)
              (V14outer2 b1 b2) =
  V14transpose
    (V14Pnext2 B (V14mk p11 p12 p12 p22)
                (V14mk a11 a12 a21 a22)
                (V14mk q11 q12 q12 q22)
                (V14outer2 b1 b2)).
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 HB.
  apply V14Mat_ext.
  all: unfold V14Pnext2, V14transpose, V14Add, V14Sub, V14Scale, V14Mul,
             V14id, V14outer2; cbn; field; try assumption; try lra; ring.
Qed.

Lemma V14Pnext2_B1 :
  forall P A Q bb : V14Mat,
  V14Pnext2 1 P A Q bb = V14PlimitB1 P A Q bb.
Proof.
  intros P A Q bb.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct bb as [b11 b12 b21 b22].
  apply V14Mat_ext.
  all: unfold V14Pnext2, V14PlimitB1, V14Add, V14Sub, V14Scale, V14Mul,
             V14transpose, V14id; cbn; field; try assumption; try lra; ring.
Qed.

Lemma V14total_covariance_law :
  forall p0 p1 m0 m1 W0 W1 : R,
  p1 = 1 - p0 ->
  forall cbar : R,
  cbar = p0 * m0 + p1 * m1 ->
  p0 * (W0 + (m0 - cbar) ^ 2) + p1 * (W1 + (m1 - cbar) ^ 2) =
  p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) - cbar ^ 2.
Proof.
  intros p0 p1 m0 m1 W0 W1 Hp cbar Hc.
  subst p1.
  subst cbar.
  ring.
Qed.

Lemma V14markov_bridge :
  forall c_start h_step i j : R,
  (c_start + h_step * i) + h_step * j = c_start + h_step * (i + j).
Proof.
  intros.
  ring.
Qed.

Lemma V14gram_isometry :
  forall Phi V Psi : V14Mat,
  V14gram_lhs Phi V Psi = V14gram_rhs Phi V Psi.
Proof.
  intros Phi V Psi.
  destruct Phi as [f11 f12 f21 f22].
  destruct V as [v11 v12 v21 v22].
  destruct Psi as [g11 g12 g21 g22].
  unfold V14gram_lhs, V14gram_rhs, V14frob, V14trace, V14Mul, V14transpose.
  cbn.
  ring.
Qed.

Theorem v0014_step10_closed_macro_evolution_and_symmetry :
  forall
    (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2
     p0 p1 m0 m1 W0 W1 cbar c_start h_step i j
     f11 f12 f21 f22 v11 v12 v21 v22 g11 g12 g21 g22 : R),
  B <> 0 ->
  p1 = 1 - p0 ->
  cbar = p0 * m0 + p1 * m1 ->
  (V14Pnext1 B (V14mk p11 p12 p12 p22)
               (V14mk a11 a12 a21 a22)
               (V14mk q11 q12 q12 q22)
               (V14outer2 b1 b2) =
   V14Pnext2 B (V14mk p11 p12 p12 p22)
               (V14mk a11 a12 a21 a22)
               (V14mk q11 q12 q12 q22)
               (V14outer2 b1 b2)) /\
  (V14Pnext2 B (V14mk p11 p12 p12 p22)
               (V14mk a11 a12 a21 a22)
               (V14mk q11 q12 q12 q22)
               (V14outer2 b1 b2) =
   V14transpose
     (V14Pnext2 B (V14mk p11 p12 p12 p22)
                 (V14mk a11 a12 a21 a22)
                 (V14mk q11 q12 q12 q22)
                 (V14outer2 b1 b2))) /\
  (V14Pnext2 1 (V14mk p11 p12 p12 p22)
               (V14mk a11 a12 a21 a22)
               (V14mk q11 q12 q12 q22)
               (V14outer2 b1 b2) =
   V14PlimitB1 (V14mk p11 p12 p12 p22)
               (V14mk a11 a12 a21 a22)
               (V14mk q11 q12 q12 q22)
               (V14outer2 b1 b2)) /\
  (p0 * (W0 + (m0 - cbar) ^ 2) + p1 * (W1 + (m1 - cbar) ^ 2) =
   p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) - cbar ^ 2) /\
  ((c_start + h_step * i) + h_step * j = c_start + h_step * (i + j)) /\
  (V14gram_lhs (V14mk f11 f12 f21 f22)
               (V14mk v11 v12 v21 v22)
               (V14mk g11 g12 g21 g22) =
   V14gram_rhs (V14mk f11 f12 f21 f22)
               (V14mk v11 v12 v21 v22)
               (V14mk g11 g12 g21 g22)).
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2
         p0 p1 m0 m1 W0 W1 cbar c_start h_step i j
         f11 f12 f21 f22 v11 v12 v21 v22 g11 g12 g21 g22
         HB Hp Hc.
  repeat split.
  - exact (V14Pnext_equiv B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 HB).
  - exact (V14Pnext2_symm B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 HB).
  - exact (V14Pnext2_B1 (V14mk p11 p12 p12 p22)
                        (V14mk a11 a12 a21 a22)
                        (V14mk q11 q12 q12 q22)
                        (V14outer2 b1 b2)).
  - exact (V14total_covariance_law p0 p1 m0 m1 W0 W1 Hp cbar Hc).
  - exact (V14markov_bridge c_start h_step i j).
  - exact (V14gram_isometry (V14mk f11 f12 f21 f22)
                            (V14mk v11 v12 v21 v22)
                            (V14mk g11 g12 g21 g22)).
Qed.
