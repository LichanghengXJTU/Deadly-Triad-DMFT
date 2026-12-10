From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record Mat2 := mkMat2 {
  m11 : R;
  m12 : R;
  m21 : R;
  m22 : R
}.

Definition mat_mul (A B : Mat2) : Mat2 :=
  mkMat2
    (m11 A * m11 B + m12 A * m21 B)
    (m11 A * m12 B + m12 A * m22 B)
    (m21 A * m11 B + m22 A * m21 B)
    (m21 A * m12 B + m22 A * m22 B).

Definition mat_transpose (A : Mat2) : Mat2 :=
  mkMat2 (m11 A) (m21 A) (m12 A) (m22 A).

Definition diag2 (x y : R) : Mat2 :=
  mkMat2 x 0 0 y.

Definition inv_diag2 (x y : R) : Mat2 :=
  mkMat2 (1 / x) 0 0 (1 / y).

Definition Vec2 := (R * R)%type.

Definition mat_vec (A : Mat2) (v : Vec2) : Vec2 :=
  (m11 A * fst v + m12 A * snd v,
   m21 A * fst v + m22 A * snd v).

Definition Kphi (k11 k22 : R) : Mat2 :=
  diag2 k11 k22.

Definition Kgram (k11 k22 : R) : Mat2 :=
  mat_mul (mat_transpose (Kphi k11 k22)) (Kphi k11 k22).

Definition Kgram_inv (k11 k22 : R) : Mat2 :=
  let G := Kgram k11 k22 in
  inv_diag2 (m11 G) (m22 G).

Definition Vraw (k11 k22 c1 c2 : R) : Vec2 :=
  mat_vec (mat_transpose (Kphi k11 k22))
          (mat_vec (Kphi k11 k22) (c1, c2)).

Definition VwLHS (k11 k22 c1 c2 : R) : Vec2 :=
  mat_vec (Kphi k11 k22)
          (mat_vec (Kgram_inv k11 k22) (Vraw k11 k22 c1 c2)).

Definition VwRHS (k11 k22 c1 c2 : R) : Vec2 :=
  mat_vec (Kphi k11 k22) (c1, c2).

Lemma pair_eq_from_components :
  forall p q : Vec2,
    fst p = fst q -> snd p = snd q -> p = q.
Proof.
  intros [a b] [c d] H1 H2.
  simpl in H1, H2.
  subst c.
  subst d.
  reflexivity.
Qed.

Theorem v0030_ngq_step07_kernel_span_projection :
  forall k11 k22 c1 c2 : R,
    k11 * k11 <> 0 ->
    k22 * k22 <> 0 ->
    VwLHS k11 k22 c1 c2 = VwRHS k11 k22 c1 c2.
Proof.
  intros k11 k22 c1 c2 Hk11 Hk22.
  apply pair_eq_from_components.
  - unfold VwLHS, VwRHS, Vraw, Kgram_inv, Kgram, Kphi,
           inv_diag2, diag2, mat_vec, mat_mul, mat_transpose.
    simpl.
    field; try assumption; nra.
  - unfold VwLHS, VwRHS, Vraw, Kgram_inv, Kgram, Kphi,
           inv_diag2, diag2, mat_vec, mat_mul, mat_transpose.
    simpl.
    field; try assumption; nra.
Qed.
