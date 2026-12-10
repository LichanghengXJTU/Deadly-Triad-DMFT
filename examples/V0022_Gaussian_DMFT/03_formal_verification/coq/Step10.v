From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record V22Mat2 := V22mkMat2 {
  v22_11 : R;
  v22_12 : R;
  v22_21 : R;
  v22_22 : R
}.

Definition v22_add (A B : V22Mat2) : V22Mat2 :=
  V22mkMat2 (v22_11 A + v22_11 B)
            (v22_12 A + v22_12 B)
            (v22_21 A + v22_21 B)
            (v22_22 A + v22_22 B).

Definition v22_neg (A : V22Mat2) : V22Mat2 :=
  V22mkMat2 (- v22_11 A) (- v22_12 A) (- v22_21 A) (- v22_22 A).

Definition v22_sub (A B : V22Mat2) : V22Mat2 :=
  v22_add A (v22_neg B).

Definition v22_scale (c : R) (A : V22Mat2) : V22Mat2 :=
  V22mkMat2 (c * v22_11 A) (c * v22_12 A) (c * v22_21 A) (c * v22_22 A).

Definition v22_mul (A B : V22Mat2) : V22Mat2 :=
  V22mkMat2
    (v22_11 A * v22_11 B + v22_12 A * v22_21 B)
    (v22_11 A * v22_12 B + v22_12 A * v22_22 B)
    (v22_21 A * v22_11 B + v22_22 A * v22_21 B)
    (v22_21 A * v22_12 B + v22_22 A * v22_22 B).

Definition v22_trans (A : V22Mat2) : V22Mat2 :=
  V22mkMat2 (v22_11 A) (v22_21 A) (v22_12 A) (v22_22 A).

Definition v22_I : V22Mat2 := V22mkMat2 1 0 0 1.

Definition v22_sym (A : V22Mat2) : Prop := v22_12 A = v22_21 A.

Definition v22_trace (A : V22Mat2) : R := v22_11 A + v22_22 A.

Lemma v22_mk_eq : forall a11 a12 a21 a22 b11 b12 b21 b22 : R,
  a11 = b11 ->
  a12 = b12 ->
  a21 = b21 ->
  a22 = b22 ->
  V22mkMat2 a11 a12 a21 a22 = V22mkMat2 b11 b12 b21 b22.
Proof.
  intros a11 a12 a21 a22 b11 b12 b21 b22 H11 H12 H21 H22.
  rewrite H11.
  rewrite H12.
  rewrite H21.
  rewrite H22.
  reflexivity.
Qed.

Lemma v22_batch_coeff : forall B : R,
  B <> 0 -> (B - 1) / B = 1 - Rinv B.
Proof.
  intros B HB.
  unfold Rdiv.
  replace ((B - 1) * / B) with (B * / B - 1 * / B) by ring.
  rewrite (Rinv_r B HB).
  ring.
Qed.

Lemma v22_scalar_div_cancel : forall p x : R,
  p <> 0 -> p * (x / p) = x.
Proof.
  intros p x Hp.
  unfold Rdiv.
  replace (p * (x * / p)) with (x * (p * / p)) by ring.
  rewrite (Rinv_r p Hp).
  ring.
Qed.

Definition v22_Pnext1 (P Amat Q bb : V22Mat2) (c d : R) : V22Mat2 :=
  v22_add
    (v22_add
       (v22_add P (v22_mul P (v22_trans Amat)))
       (v22_add (v22_mul Amat P) (v22_scale c (v22_sub Q bb))))
    (v22_scale d (v22_mul (v22_mul Amat P) (v22_trans Amat))).

Definition v22_Pnext2 (P Amat Q bb : V22Mat2) (c : R) : V22Mat2 :=
  v22_add
    (v22_mul (v22_mul (v22_add v22_I Amat) P) (v22_trans (v22_add v22_I Amat)))
    (v22_scale c
       (v22_sub (v22_sub Q bb) (v22_mul (v22_mul Amat P) (v22_trans Amat)))).

Definition v22_Pboundary (P Amat Q bb : V22Mat2) : V22Mat2 :=
  v22_add
    (v22_add
       (v22_add P (v22_mul P (v22_trans Amat)))
       (v22_mul Amat P))
    (v22_sub Q bb).

Lemma v22_Pnext_equiv : forall (P Amat Q bb : V22Mat2) (c d : R),
  d = 1 - c ->
  v22_Pnext1 P Amat Q bb c d = v22_Pnext2 P Amat Q bb c.
Proof.
  intros P Amat Q bb c d Hd.
  rewrite Hd.
  unfold v22_Pnext1, v22_Pnext2, v22_add, v22_sub, v22_neg,
         v22_scale, v22_mul, v22_trans, v22_I.
  apply v22_mk_eq; simpl; ring.
Qed.

Lemma v22_Pnext_equiv_batch : forall (P Amat Q bb : V22Mat2) (B : R),
  B <> 0 ->
  v22_Pnext1 P Amat Q bb (Rinv B) ((B - 1) / B) =
  v22_Pnext2 P Amat Q bb (Rinv B).
Proof.
  intros P Amat Q bb B HB.
  apply v22_Pnext_equiv.
  apply v22_batch_coeff.
  exact HB.
Qed.

Lemma v22_Pnext2_trans_eq : forall (P Amat Q bb : V22Mat2) (c : R),
  v22_sym P -> v22_sym Q -> v22_sym bb ->
  v22_trans (v22_Pnext2 P Amat Q bb c) = v22_Pnext2 P Amat Q bb c.
Proof.
  intros P Amat Q bb c HP HQ Hbb.
  unfold v22_sym in HP, HQ, Hbb.
  destruct P as [p11 p12 p21 p22].
  destruct Amat as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct bb as [b11 b12 b21 b22].
  simpl in HP.
  simpl in HQ.
  simpl in Hbb.
  unfold v22_Pnext2, v22_add, v22_sub, v22_neg,
         v22_scale, v22_mul, v22_trans, v22_I.
  simpl.
  repeat rewrite <- HP.
  repeat rewrite <- HQ.
  repeat rewrite <- Hbb.
  apply v22_mk_eq; simpl; ring.
Qed.

Lemma v22_Pnext2_boundary : forall P Amat Q bb : V22Mat2,
  v22_Pnext2 P Amat Q bb 1 = v22_Pboundary P Amat Q bb.
Proof.
  intros P Amat Q bb.
  unfold v22_Pnext2, v22_Pboundary, v22_add, v22_sub, v22_neg,
         v22_scale, v22_mul, v22_trans, v22_I.
  apply v22_mk_eq; simpl; ring.
Qed.

Lemma v22_total_covariance :
  forall p0 p1 m0 m1 W0 W1 : R,
  p0 + p1 = 1 ->
  p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
  p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
  =
  p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
  (p0 * m0 + p1 * m1) ^ 2.
Proof.
  intros p0 p1 m0 m1 W0 W1 Hp.
  replace p1 with (1 - p0) by lra.
  ring.
Qed.

Lemma v22_markov_bridge :
  forall p0 p1 k00 k01 k10 k11 mu0 mu1 b0 b1
         pn0 pn1 mun0 mun1 : R,
  pn0 <> 0 ->
  pn1 <> 0 ->
  pn0 = p0 * k00 + p1 * k10 ->
  pn1 = p0 * k01 + p1 * k11 ->
  mun0 = (p0 * k00 * (mu0 + b0) + p1 * k10 * (mu1 + b1)) / pn0 ->
  mun1 = (p0 * k01 * (mu0 + b0) + p1 * k11 * (mu1 + b1)) / pn1 ->
  and
    (pn0 * mun0 = p0 * k00 * (mu0 + b0) + p1 * k10 * (mu1 + b1))
    (pn1 * mun1 = p0 * k01 * (mu0 + b0) + p1 * k11 * (mu1 + b1)).
Proof.
  intros p0 p1 k00 k01 k10 k11 mu0 mu1 b0 b1
         pn0 pn1 mun0 mun1 Hn0 Hn1 Hp0 Hp1 Hmu0 Hmu1.
  split.
  - rewrite Hmu0.
    apply v22_scalar_div_cancel.
    exact Hn0.
  - rewrite Hmu1.
    apply v22_scalar_div_cancel.
    exact Hn1.
Qed.

Definition v22_Pab (Phi V Psi : V22Mat2) : V22Mat2 :=
  v22_mul (v22_mul (v22_trans Phi) V) Psi.

Definition v22_frob_lhs (Phi V Psi : V22Mat2) : R :=
  v22_trace
    (v22_mul (v22_Pab Phi V Psi) (v22_trans (v22_Pab Phi V Psi))).

Definition v22_frob_rhs (Phi V Psi : V22Mat2) : R :=
  v22_trace
    (v22_mul
      (v22_mul
        (v22_mul (v22_mul Phi (v22_trans Phi)) V)
        (v22_mul Psi (v22_trans Psi)))
      (v22_trans V)).

Lemma v22_frob_gram_isometry : forall Phi V Psi : V22Mat2,
  v22_frob_lhs Phi V Psi = v22_frob_rhs Phi V Psi.
Proof.
  intros Phi V Psi.
  unfold v22_frob_lhs, v22_frob_rhs, v22_Pab, v22_trace, v22_mul, v22_trans.
  simpl.
  ring.
Qed.

Theorem v0022_step10_closed_macro_evolution_and_symmetry :
  and
    (forall (P Amat Q bb : V22Mat2) (B : R),
      B <> 0 ->
      v22_Pnext1 P Amat Q bb (Rinv B) ((B - 1) / B) =
      v22_Pnext2 P Amat Q bb (Rinv B))
    (and
      (forall (P Amat Q bb : V22Mat2) (c : R),
        v22_sym P -> v22_sym Q -> v22_sym bb ->
        v22_trans (v22_Pnext2 P Amat Q bb c) =
        v22_Pnext2 P Amat Q bb c)
      (and
        (forall P Amat Q bb : V22Mat2,
          v22_Pnext2 P Amat Q bb 1 = v22_Pboundary P Amat Q bb)
        (and
          (forall (q0 q1 qm0 qm1 qW0 qW1 : R),
            q0 + q1 = 1 ->
            q0 * (qW0 + (qm0 - (q0 * qm0 + q1 * qm1)) ^ 2) +
            q1 * (qW1 + (qm1 - (q0 * qm0 + q1 * qm1)) ^ 2)
            = q0 * (qW0 + qm0 ^ 2) + q1 * (qW1 + qm1 ^ 2) -
              (q0 * qm0 + q1 * qm1) ^ 2)
          (and
            (forall (r0 r1 rk00 rk01 rk10 rk11 rmu0 rmu1 rb0 rb1
                     rpn0 rpn1 rmun0 rmun1 : R),
              rpn0 <> 0 -> rpn1 <> 0 ->
              rpn0 = r0 * rk00 + r1 * rk10 ->
              rpn1 = r0 * rk01 + r1 * rk11 ->
              rmun0 = (r0 * rk00 * (rmu0 + rb0) + r1 * rk10 * (rmu1 + rb1)) / rpn0 ->
              rmun1 = (r0 * rk01 * (rmu0 + rb0) + r1 * rk11 * (rmu1 + rb1)) / rpn1 ->
              and
                (rpn0 * rmun0 = r0 * rk00 * (rmu0 + rb0) + r1 * rk10 * (rmu1 + rb1))
                (rpn1 * rmun1 = r0 * rk01 * (rmu0 + rb0) + r1 * rk11 * (rmu1 + rb1)))
            (forall Phi V Psi : V22Mat2,
              v22_frob_lhs Phi V Psi = v22_frob_rhs Phi V Psi))))).
Proof.
  split.
  - exact v22_Pnext_equiv_batch.
  - split.
    + exact v22_Pnext2_trans_eq.
    + split.
      * exact v22_Pnext2_boundary.
      * split.
        -- exact v22_total_covariance.
        -- split.
           ++ exact v22_markov_bridge.
           ++ exact v22_frob_gram_isometry.
Qed.
