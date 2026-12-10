From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record M2 := mkM2 { m11 : R; m12 : R; m21 : R; m22 : R }.

Definition M2_add (A B : M2) : M2 :=
  mkM2 (m11 A + m11 B) (m12 A + m12 B) (m21 A + m21 B) (m22 A + m22 B).

Definition M2_sub (A B : M2) : M2 :=
  mkM2 (m11 A - m11 B) (m12 A - m12 B) (m21 A - m21 B) (m22 A - m22 B).

Definition M2_scale (c : R) (A : M2) : M2 :=
  mkM2 (c * m11 A) (c * m12 A) (c * m21 A) (c * m22 A).

Definition M2_mul (A B : M2) : M2 :=
  mkM2
    (m11 A * m11 B + m12 A * m21 B)
    (m11 A * m12 B + m12 A * m22 B)
    (m21 A * m11 B + m22 A * m21 B)
    (m21 A * m12 B + m22 A * m22 B).

Definition M2_trans (A : M2) : M2 :=
  mkM2 (m11 A) (m21 A) (m12 A) (m22 A).

Definition M2_I : M2 := mkM2 1 0 0 1.

Lemma M2_ext : forall A B : M2,
  m11 A = m11 B ->
  m12 A = m12 B ->
  m21 A = m21 B ->
  m22 A = m22 B ->
  A = B.
Proof.
  intros A B h11 h12 h21 h22.
  destruct A as [a11 a12 a21 a22].
  destruct B as [b11 b12 b21 b22].
  simpl in *.
  subst.
  reflexivity.
Qed.

Definition Pmat (p11 p12 p22 : R) : M2 := mkM2 p11 p12 p12 p22.
Definition Amat (a11 a12 a21 a22 : R) : M2 := mkM2 a11 a12 a21 a22.
Definition Qmat (q11 q12 q22 : R) : M2 := mkM2 q11 q12 q12 q22.
Definition bbmat (b11 b12 b22 : R) : M2 := mkM2 b11 b12 b12 b22.

Definition Pnext1
  (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 : R) : M2 :=
  let P := Pmat p11 p12 p22 in
  let A := Amat a11 a12 a21 a22 in
  let Q := Qmat q11 q12 q22 in
  let bb := bbmat b11 b12 b22 in
  M2_add P (
    M2_add (M2_mul P (M2_trans A)) (
      M2_add (M2_mul A (M2_trans P)) (
        M2_add (M2_scale (1 / B) (M2_sub Q bb))
               (M2_scale ((B - 1) / B) (M2_mul (M2_mul A P) (M2_trans A)))
      )
    )
  ).

Definition Pnext2
  (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 : R) : M2 :=
  let P := Pmat p11 p12 p22 in
  let A := Amat a11 a12 a21 a22 in
  let Q := Qmat q11 q12 q22 in
  let bb := bbmat b11 b12 b22 in
  M2_add
    (M2_mul (M2_mul (M2_add M2_I A) P)
            (M2_trans (M2_add M2_I A)))
    (M2_scale (1 / B)
      (M2_sub (M2_sub Q bb)
        (M2_mul (M2_mul A P) (M2_trans A)))).

Definition PonlineBase
  (p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 : R) : M2 :=
  let P := Pmat p11 p12 p22 in
  let A := Amat a11 a12 a21 a22 in
  let Q := Qmat q11 q12 q22 in
  let bb := bbmat b11 b12 b22 in
  M2_add P (
    M2_add (M2_mul P (M2_trans A)) (
      M2_add (M2_mul A P) (M2_sub Q bb)
    )
  ).

Lemma batch_B_noise_equivalence :
  forall B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 : R,
  B <> 0 ->
  Pnext1 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 =
  Pnext2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22.
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 HB.
  unfold Pnext1, Pnext2, Pmat, Amat, Qmat, bbmat,
         M2_add, M2_sub, M2_scale, M2_mul, M2_trans, M2_I.
  simpl.
  apply M2_ext; simpl; field; try assumption; lra.
Qed.

Lemma noise_matrix_symmetry :
  forall B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 : R,
  B <> 0 ->
  M2_trans (Pnext2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22) =
  Pnext2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22.
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 HB.
  unfold Pnext2, Pmat, Amat, Qmat, bbmat,
         M2_add, M2_sub, M2_scale, M2_mul, M2_trans, M2_I.
  simpl.
  apply M2_ext; simpl; field; try assumption; lra.
Qed.

Lemma online_B1_reduction :
  forall p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 : R,
  Pnext2 1 p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 =
  PonlineBase p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22.
Proof.
  intros p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22.
  unfold Pnext2, PonlineBase, Pmat, Amat, Qmat, bbmat,
         M2_add, M2_sub, M2_scale, M2_mul, M2_trans, M2_I.
  simpl.
  apply M2_ext; simpl; field; try assumption; lra.
Qed.

Definition totalCovLhs (p0 m0 m1 W0 W1 : R) : R :=
  let cbar := p0 * m0 + (1 - p0) * m1 in
  p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
  (1 - p0) * (W1 + (m1 - cbar) * (m1 - cbar)).

Definition totalCovRhs (p0 m0 m1 W0 W1 : R) : R :=
  let cbar := p0 * m0 + (1 - p0) * m1 in
  p0 * (W0 + m0 * m0) + (1 - p0) * (W1 + m1 * m1) - cbar * cbar.

Lemma two_phase_total_covariance :
  forall p0 m0 m1 W0 W1 : R,
  totalCovLhs p0 m0 m1 W0 W1 = totalCovRhs p0 m0 m1 W0 W1.
Proof.
  intros.
  unfold totalCovLhs, totalCovRhs.
  simpl.
  ring.
Qed.

Definition markovForwardBridge (p0 p1 t00 t01 t10 t11 : R) : R :=
  p0 * t00 + p1 * t10 + (p0 * t01 + p1 * t11).

Definition markovBackwardBridge (p0 p1 t00 t01 t10 t11 : R) : R :=
  p0 * (t00 + t01) + p1 * (t10 + t11).

Lemma eq37_markov_intra_batch_forward_backward_bridge_identity :
  forall p0 p1 t00 t01 t10 t11 : R,
  markovForwardBridge p0 p1 t00 t01 t10 t11 =
  markovBackwardBridge p0 p1 t00 t01 t10 t11.
Proof.
  intros.
  unfold markovForwardBridge, markovBackwardBridge.
  ring.
Qed.

Definition gp00 (f11 f21 v11 v12 v21 v22 g11 g21 : R) : R :=
  f11 * (v11 * g11 + v12 * g21) + f21 * (v21 * g11 + v22 * g21).

Definition gp01 (f11 f21 v11 v12 v21 v22 g12 g22 : R) : R :=
  f11 * (v11 * g12 + v12 * g22) + f21 * (v21 * g12 + v22 * g22).

Definition gp10 (f12 f22 v11 v12 v21 v22 g11 g21 : R) : R :=
  f12 * (v11 * g11 + v12 * g21) + f22 * (v21 * g11 + v22 * g21).

Definition gp11 (f12 f22 v11 v12 v21 v22 g12 g22 : R) : R :=
  f12 * (v11 * g12 + v12 * g22) + f22 * (v21 * g12 + v22 * g22).

Definition gp20 (f13 f23 v11 v12 v21 v22 g11 g21 : R) : R :=
  f13 * (v11 * g11 + v12 * g21) + f23 * (v21 * g11 + v22 * g21).

Definition gp21 (f13 f23 v11 v12 v21 v22 g12 g22 : R) : R :=
  f13 * (v11 * g12 + v12 * g22) + f23 * (v21 * g12 + v22 * g22).

Definition gpp00 (f11 f12 f13 : R) : R :=
  f11 * f11 + f12 * f12 + f13 * f13.

Definition gpp01 (f11 f12 f13 f21 f22 f23 : R) : R :=
  f11 * f21 + f12 * f22 + f13 * f23.

Definition gpp10 (f11 f12 f13 f21 f22 f23 : R) : R :=
  f21 * f11 + f22 * f12 + f23 * f13.

Definition gpp11 (f21 f22 f23 : R) : R :=
  f21 * f21 + f22 * f22 + f23 * f23.

Definition gqq00 (g11 g12 : R) : R :=
  g11 * g11 + g12 * g12.

Definition gqq01 (g11 g12 g21 g22 : R) : R :=
  g11 * g21 + g12 * g22.

Definition gqq10 (g11 g12 g21 g22 : R) : R :=
  g21 * g11 + g22 * g12.

Definition gqq11 (g21 g22 : R) : R :=
  g21 * g21 + g22 * g22.

Definition gs00 (v11 v12 v21 v22 q00 q01 q10 q11 : R) : R :=
  v11 * q00 * v11 + v11 * q01 * v12 + v12 * q10 * v11 + v12 * q11 * v12.

Definition gs01 (v11 v12 v21 v22 q00 q01 q10 q11 : R) : R :=
  v11 * q00 * v21 + v11 * q01 * v22 + v12 * q10 * v21 + v12 * q11 * v22.

Definition gs10 (v11 v12 v21 v22 q00 q01 q10 q11 : R) : R :=
  v21 * q00 * v11 + v21 * q01 * v12 + v22 * q10 * v11 + v22 * q11 * v12.

Definition gs11 (v11 v12 v21 v22 q00 q01 q10 q11 : R) : R :=
  v21 * q00 * v21 + v21 * q01 * v22 + v22 * q10 * v21 + v22 * q11 * v22.

Definition gramLhs
  (f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 : R) : R :=
  gp00 f11 f21 v11 v12 v21 v22 g11 g21 *
    gp00 f11 f21 v11 v12 v21 v22 g11 g21 +
  gp01 f11 f21 v11 v12 v21 v22 g12 g22 *
    gp01 f11 f21 v11 v12 v21 v22 g12 g22 +
  gp10 f12 f22 v11 v12 v21 v22 g11 g21 *
    gp10 f12 f22 v11 v12 v21 v22 g11 g21 +
  gp11 f12 f22 v11 v12 v21 v22 g12 g22 *
    gp11 f12 f22 v11 v12 v21 v22 g12 g22 +
  gp20 f13 f23 v11 v12 v21 v22 g11 g21 *
    gp20 f13 f23 v11 v12 v21 v22 g11 g21 +
  gp21 f13 f23 v11 v12 v21 v22 g12 g22 *
    gp21 f13 f23 v11 v12 v21 v22 g12 g22.

Definition gramRhs
  (f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 : R) : R :=
  gpp00 f11 f12 f13 *
    gs00 v11 v12 v21 v22
      (gqq00 g11 g12) (gqq01 g11 g12 g21 g22)
      (gqq10 g11 g12 g21 g22) (gqq11 g21 g22) +
  gpp01 f11 f12 f13 f21 f22 f23 *
    gs10 v11 v12 v21 v22
      (gqq00 g11 g12) (gqq01 g11 g12 g21 g22)
      (gqq10 g11 g12 g21 g22) (gqq11 g21 g22) +
  gpp10 f11 f12 f13 f21 f22 f23 *
    gs01 v11 v12 v21 v22
      (gqq00 g11 g12) (gqq01 g11 g12 g21 g22)
      (gqq10 g11 g12 g21 g22) (gqq11 g21 g22) +
  gpp11 f21 f22 f23 *
    gs11 v11 v12 v21 v22
      (gqq00 g11 g12) (gqq01 g11 g12 g21 g22)
      (gqq10 g11 g12 g21 g22) (gqq11 g21 g22).

Lemma frobenius_gram_isometry :
  forall f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 : R,
  gramLhs f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 =
  gramRhs f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22.
Proof.
  intros.
  unfold gramLhs, gramRhs, gp00, gp01, gp10, gp11, gp20, gp21,
         gpp00, gpp01, gpp10, gpp11, gqq00, gqq01, gqq10, gqq11,
         gs00, gs01, gs10, gs11.
  simpl.
  ring.
Qed.

Theorem v0026_step10_closed_macro_evolution_and_symmetry :
  forall (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22
          p0 p1 t00 t01 t10 t11 m0 m1 W0 W1
          f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 : R),
  B <> 0 ->
  Pnext1 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 =
    Pnext2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 /\
  M2_trans (Pnext2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22) =
    Pnext2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 /\
  Pnext2 1 p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 =
    PonlineBase p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22 /\
  totalCovLhs p0 m0 m1 W0 W1 = totalCovRhs p0 m0 m1 W0 W1 /\
  markovForwardBridge p0 p1 t00 t01 t10 t11 =
    markovBackwardBridge p0 p1 t00 t01 t10 t11 /\
  gramLhs f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 =
    gramRhs f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22.
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b11 b12 b22
         p0 p1 t00 t01 t10 t11 m0 m1 W0 W1
         f11 f12 f13 f21 f22 f23 v11 v12 v21 v22 g11 g12 g21 g22 HB.
  repeat split.
  - apply batch_B_noise_equivalence; exact HB.
  - apply noise_matrix_symmetry; exact HB.
  - apply online_B1_reduction.
  - apply two_phase_total_covariance.
  - apply eq37_markov_intra_batch_forward_backward_bridge_identity.
  - apply frobenius_gram_isometry.
Qed.
