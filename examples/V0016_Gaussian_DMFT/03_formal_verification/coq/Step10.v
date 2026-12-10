From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record Mat2 := mkMat2 {
  m11 : R;
  m12 : R;
  m21 : R;
  m22 : R
}.

Definition madd (A B : Mat2) : Mat2 :=
  mkMat2 (m11 A + m11 B) (m12 A + m12 B) (m21 A + m21 B) (m22 A + m22 B).

Definition msub (A B : Mat2) : Mat2 :=
  mkMat2 (m11 A - m11 B) (m12 A - m12 B) (m21 A - m21 B) (m22 A - m22 B).

Definition mscale (c : R) (A : Mat2) : Mat2 :=
  mkMat2 (c * m11 A) (c * m12 A) (c * m21 A) (c * m22 A).

Definition mmul (A B : Mat2) : Mat2 :=
  mkMat2
    (m11 A * m11 B + m12 A * m21 B)
    (m11 A * m12 B + m12 A * m22 B)
    (m21 A * m11 B + m22 A * m21 B)
    (m21 A * m12 B + m22 A * m22 B).

Definition mtrans (A : Mat2) : Mat2 :=
  mkMat2 (m11 A) (m21 A) (m12 A) (m22 A).

Definition mI : Mat2 := mkMat2 1 0 0 1.

Definition mtr (A : Mat2) : R := m11 A + m22 A.

Definition frob_sq (A : Mat2) : R :=
  m11 A * m11 A + m12 A * m12 A + m21 A * m21 A + m22 A * m22 A.

Definition cbar (p0 p1 mu0 mu1 : R) : R := p0 * mu0 + p1 * mu1.

Definition pnext1 (B : R) (P A Q C : Mat2) : Mat2 :=
  madd
    (madd
      (madd
        (madd P (mmul P (mtrans A)))
        (mmul A (mtrans P)))
      (mscale (1 / B) (msub Q C)))
    (mscale ((B - 1) / B) (mmul (mmul A P) (mtrans A))).

Definition pnext2 (B : R) (P A Q C : Mat2) : Mat2 :=
  madd
    (mmul (mmul (madd mI A) P) (mtrans (madd mI A)))
    (mscale (1 / B) (msub (msub Q C) (mmul (mmul A P) (mtrans A)))).

Definition pnext_online_B1 (P A Q C : Mat2) : Mat2 :=
  madd
    (madd
      (madd P (mmul P (mtrans A)))
      (mmul A P))
    (msub Q C).

Lemma Mat2_eq : forall A B : Mat2,
  m11 A = m11 B ->
  m12 A = m12 B ->
  m21 A = m21 B ->
  m22 A = m22 B ->
  A = B.
Proof.
  intros A B h11 h12 h21 h22.
  destruct A as [x11 x12 x21 x22].
  destruct B as [y11 y12 y21 y22].
  simpl in *.
  subst.
  reflexivity.
Qed.

Lemma pnext1_pnext2 :
  forall (B : R) (P A Q C : Mat2),
    B <> 0 ->
    P = mtrans P ->
    pnext1 B P A Q C = pnext2 B P A Q C.
Proof.
  intros B P A Q C HB HP.
  destruct P as [p11 p12 p21 p22].
  destruct A as [x11 x12 x21 x22].
  destruct Q as [q11 q12 q21 q22].
  destruct C as [c11 c12 c21 c22].
  simpl in HP.
  pose proof (f_equal (fun M : Mat2 => m12 M) HP) as Hp12.
  simpl in Hp12.
  subst p12.
  unfold pnext1, pnext2.
  apply Mat2_eq; unfold madd, msub, mscale, mmul, mtrans, mI; simpl; field; lra.
Qed.

Lemma mtrans_pnext2 :
  forall (B : R) (P A Q C : Mat2),
    B <> 0 ->
    P = mtrans P ->
    Q = mtrans Q ->
    C = mtrans C ->
    mtrans (pnext2 B P A Q C) = pnext2 B P A Q C.
Proof.
  intros B P A Q C HB HP HQ HC.
  destruct P as [p11 p12 p21 p22].
  destruct A as [x11 x12 x21 x22].
  destruct Q as [q11 q12 q21 q22].
  destruct C as [c11 c12 c21 c22].
  simpl in HP, HQ, HC.
  pose proof (f_equal (fun M : Mat2 => m12 M) HP) as Hp12.
  pose proof (f_equal (fun M : Mat2 => m12 M) HQ) as Hq12.
  pose proof (f_equal (fun M : Mat2 => m12 M) HC) as Hc12.
  simpl in Hp12, Hq12, Hc12.
  subst p12. subst q12. subst c12.
  unfold pnext2.
  apply Mat2_eq; unfold madd, msub, mscale, mmul, mtrans, mI; simpl; field; lra.
Qed.

Lemma pnext2_B1_reduction :
  forall (P A Q C : Mat2),
    P = mtrans P ->
    pnext2 1 P A Q C = pnext_online_B1 P A Q C.
Proof.
  intros P A Q C HP.
  destruct P as [p11 p12 p21 p22].
  destruct A as [x11 x12 x21 x22].
  destruct Q as [q11 q12 q21 q22].
  destruct C as [c11 c12 c21 c22].
  simpl in HP.
  pose proof (f_equal (fun M : Mat2 => m12 M) HP) as Hp12.
  simpl in Hp12.
  subst p12.
  unfold pnext2, pnext_online_B1.
  apply Mat2_eq; unfold madd, msub, mscale, mmul, mtrans, mI; simpl; field; lra.
Qed.

Lemma two_phase_total_covariance :
  forall p0 p1 mu0 mu1 W0 W1 : R,
    p0 + p1 = 1 ->
    p0 * (W0 + (mu0 - cbar p0 p1 mu0 mu1) ^ 2) +
    p1 * (W1 + (mu1 - cbar p0 p1 mu0 mu1) ^ 2) =
    p0 * (W0 + mu0 ^ 2) + p1 * (W1 + mu1 ^ 2) -
    (cbar p0 p1 mu0 mu1) ^ 2.
Proof.
  intros p0 p1 mu0 mu1 W0 W1 Hp.
  unfold cbar.
  replace p1 with (1 - p0) by lra.
  ring.
Qed.

Lemma frobenius_gram_isometry :
  forall Phi Psi V : Mat2,
    frob_sq (mmul (mmul (mtrans Phi) V) Psi) =
    mtr (mmul (mmul (mmul (mmul Phi (mtrans Phi)) V)
              (mmul Psi (mtrans Psi))) (mtrans V)).
Proof.
  intros Phi Psi V.
  destruct Phi as [ph11 ph12 ph21 ph22].
  destruct Psi as [ps11 ps12 ps21 ps22].
  destruct V as [v11 v12 v21 v22].
  unfold frob_sq, mtr, mmul, mtrans.
  simpl.
  ring.
Qed.

Theorem v0016_step10_closed_macro_evolution_and_symmetry :
  forall (B : R) (P A Q C : Mat2)
         (p0 p1 mu0 mu1 W0 W1 : R)
         (Phi Psi V : Mat2),
    B <> 0 ->
    P = mtrans P ->
    Q = mtrans Q ->
    C = mtrans C ->
    p0 + p1 = 1 ->
    (pnext1 B P A Q C = pnext2 B P A Q C) /\
    (mtrans (pnext2 B P A Q C) = pnext2 B P A Q C) /\
    (pnext2 1 P A Q C = pnext_online_B1 P A Q C) /\
    (p0 * (W0 + (mu0 - cbar p0 p1 mu0 mu1) ^ 2) +
     p1 * (W1 + (mu1 - cbar p0 p1 mu0 mu1) ^ 2) =
     p0 * (W0 + mu0 ^ 2) + p1 * (W1 + mu1 ^ 2) -
     (cbar p0 p1 mu0 mu1) ^ 2) /\
    (frob_sq (mmul (mmul (mtrans Phi) V) Psi) =
     mtr (mmul (mmul (mmul (mmul Phi (mtrans Phi)) V)
               (mmul Psi (mtrans Psi))) (mtrans V))).
Proof.
  intros B P A Q C p0 p1 mu0 mu1 W0 W1 Phi Psi V HB HP HQ HC Hp.
  repeat split.
  - apply pnext1_pnext2; assumption.
  - apply mtrans_pnext2; assumption.
  - apply pnext2_B1_reduction; assumption.
  - apply two_phase_total_covariance; assumption.
  - apply frobenius_gram_isometry.
Qed.
