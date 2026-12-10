From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record V29M2 : Type := V29mkM2 {
  v29_11 : R;
  v29_12 : R;
  v29_21 : R;
  v29_22 : R
}.

Definition V29add (X Y : V29M2) : V29M2 :=
  V29mkM2 (v29_11 X + v29_11 Y)
          (v29_12 X + v29_12 Y)
          (v29_21 X + v29_21 Y)
          (v29_22 X + v29_22 Y).

Definition V29sub (X Y : V29M2) : V29M2 :=
  V29mkM2 (v29_11 X - v29_11 Y)
          (v29_12 X - v29_12 Y)
          (v29_21 X - v29_21 Y)
          (v29_22 X - v29_22 Y).

Definition V29mul (X Y : V29M2) : V29M2 :=
  V29mkM2
    (v29_11 X * v29_11 Y + v29_12 X * v29_21 Y)
    (v29_11 X * v29_12 Y + v29_12 X * v29_22 Y)
    (v29_21 X * v29_11 Y + v29_22 X * v29_21 Y)
    (v29_21 X * v29_12 Y + v29_22 X * v29_22 Y).

Definition V29trans (X : V29M2) : V29M2 :=
  V29mkM2 (v29_11 X) (v29_21 X) (v29_12 X) (v29_22 X).

Definition V29scale (c : R) (X : V29M2) : V29M2 :=
  V29mkM2 (c * v29_11 X) (c * v29_12 X) (c * v29_21 X) (c * v29_22 X).

Definition V29I : V29M2 := V29mkM2 1 0 0 1.

Definition V29trace2 (X : V29M2) : R := v29_11 X + v29_22 X.

Definition V29pnext1 (c : R) (P A Q Rm : V29M2) : V29M2 :=
  V29add
    (V29add
      (V29add
        (V29add P (V29mul P (V29trans A)))
        (V29mul A P))
      (V29scale c (V29sub Q Rm)))
    (V29scale (1 - c) (V29mul (V29mul A P) (V29trans A))).

Definition V29pnext2 (c : R) (P A Q Rm : V29M2) : V29M2 :=
  V29add
    (V29mul (V29mul (V29add V29I A) P) (V29trans (V29add V29I A)))
    (V29scale c (V29sub (V29sub Q Rm) (V29mul (V29mul A P) (V29trans A)))).

Definition V29pnext1B (B : R) (P A Q Rm : V29M2) : V29M2 :=
  V29add
    (V29add
      (V29add
        (V29add P (V29mul P (V29trans A)))
        (V29mul A P))
      (V29scale (1 / B) (V29sub Q Rm)))
    (V29scale ((B - 1) / B) (V29mul (V29mul A P) (V29trans A))).

Definition V29online (P A Q Rm : V29M2) : V29M2 :=
  V29add
    (V29add
      (V29add P (V29mul P (V29trans A)))
      (V29mul A P))
    (V29sub Q Rm).

Lemma V29M2_eq : forall a11 a12 a21 a22 b11 b12 b21 b22 : R,
  a11 = b11 -> a12 = b12 -> a21 = b21 -> a22 = b22 ->
  V29mkM2 a11 a12 a21 a22 = V29mkM2 b11 b12 b21 b22.
Proof.
  intros a11 a12 a21 a22 b11 b12 b21 b22 H11 H12 H21 H22.
  subst.
  reflexivity.
Qed.

Lemma v29_pnext1_equiv : forall c P A Q Rm,
  V29pnext1 c P A Q Rm = V29pnext2 c P A Q Rm.
Proof.
  intros c P A Q Rm.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct Rm as [r11 r12 r21 r22].
  unfold V29pnext1, V29pnext2, V29add, V29sub, V29mul, V29trans, V29scale, V29I.
  simpl.
  apply V29M2_eq; ring.
Qed.

Lemma v29_pnext1B_equiv : forall B P A Q Rm,
  B <> 0 ->
  V29pnext1B B P A Q Rm = V29pnext2 (1 / B) P A Q Rm.
Proof.
  intros B P A Q Rm HB.
  unfold V29pnext1B.
  replace ((B - 1) / B) with (1 - 1 / B) by (field; exact HB).
  change (V29pnext1 (1 / B) P A Q Rm = V29pnext2 (1 / B) P A Q Rm).
  apply v29_pnext1_equiv.
Qed.

Lemma v29_pnext2_B1 : forall P A Q Rm,
  V29pnext2 1 P A Q Rm = V29online P A Q Rm.
Proof.
  intros P A Q Rm.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct Rm as [r11 r12 r21 r22].
  unfold V29pnext2, V29online, V29add, V29sub, V29mul, V29trans, V29scale, V29I.
  simpl.
  apply V29M2_eq; ring.
Qed.

Lemma v29_pnext2_sym : forall c P A Q Rm,
  V29trans P = P ->
  V29trans (V29sub Q Rm) = V29sub Q Rm ->
  V29trans (V29pnext2 c P A Q Rm) = V29pnext2 c P A Q Rm.
Proof.
  intros c P A Q Rm HP HQ.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct Rm as [r11 r12 r21 r22].
  simpl in HP, HQ.
  assert (Hp : p12 = p21).
  { apply (f_equal (fun X : V29M2 => v29_21 X)) in HP.
    unfold V29trans in HP.
    simpl in HP.
    exact HP. }
  assert (Hq : q12 - r12 = q21 - r21).
  { apply (f_equal (fun X : V29M2 => v29_21 X)) in HQ.
    unfold V29sub, V29trans in HQ.
    simpl in HQ.
    exact HQ. }
  unfold V29pnext2, V29add, V29sub, V29mul, V29trans, V29scale, V29I.
  simpl.
  rewrite Hp.
  rewrite Hq.
  apply V29M2_eq; ring.
Qed.

Lemma v29_total_cov : forall p0 p1 m0 m1 W0 W1,
  p1 = 1 - p0 ->
  p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
  p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
  =
  p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
  (p0 * m0 + p1 * m1) ^ 2.
Proof.
  intros p0 p1 m0 m1 W0 W1 Hp1.
  rewrite Hp1.
  ring.
Qed.

Lemma v29_markov_two_step_rows : forall a11 a12 a21 a22,
  a11 + a12 = 1 ->
  a21 + a22 = 1 ->
  and ((a11 * a11 + a12 * a21) + (a11 * a12 + a12 * a22) = 1)
      ((a21 * a11 + a22 * a21) + (a21 * a12 + a22 * a22) = 1).
Proof.
  intros a11 a12 a21 a22 H1 H2.
  assert (H12 : a12 = 1 - a11) by lra.
  assert (H22 : a22 = 1 - a21) by lra.
  rewrite H12, H22.
  split; ring.
Qed.

Definition v29_gram_lhs
  (phi11 phi12 phi13 phi21 phi22 phi23 : R)
  (v11 v12 v21 v22 : R)
  (psi11 psi12 psi21 psi22 : R) : R :=
  let p11 := phi11 * v11 * psi11 + phi11 * v12 * psi21 +
             phi21 * v21 * psi11 + phi21 * v22 * psi21 in
  let p12 := phi11 * v11 * psi12 + phi11 * v12 * psi22 +
             phi21 * v21 * psi12 + phi21 * v22 * psi22 in
  let p21 := phi12 * v11 * psi11 + phi12 * v12 * psi21 +
             phi22 * v21 * psi11 + phi22 * v22 * psi21 in
  let p22 := phi12 * v11 * psi12 + phi12 * v12 * psi22 +
             phi22 * v21 * psi12 + phi22 * v22 * psi22 in
  let p31 := phi13 * v11 * psi11 + phi13 * v12 * psi21 +
             phi23 * v21 * psi11 + phi23 * v22 * psi21 in
  let p32 := phi13 * v11 * psi12 + phi13 * v12 * psi22 +
             phi23 * v21 * psi12 + phi23 * v22 * psi22 in
  p11 ^ 2 + p12 ^ 2 + p21 ^ 2 + p22 ^ 2 + p31 ^ 2 + p32 ^ 2.

Definition v29_gram_rhs
  (phi11 phi12 phi13 phi21 phi22 phi23 : R)
  (v11 v12 v21 v22 : R)
  (psi11 psi12 psi21 psi22 : R) : R :=
  let pp11 := phi11 * phi11 + phi12 * phi12 + phi13 * phi13 in
  let pp12 := phi11 * phi21 + phi12 * phi22 + phi13 * phi23 in
  let pp22 := phi21 * phi21 + phi22 * phi22 + phi23 * phi23 in
  let ss11 := psi11 * psi11 + psi12 * psi12 in
  let ss12 := psi11 * psi21 + psi12 * psi22 in
  let ss22 := psi21 * psi21 + psi22 * psi22 in
  let PhiPhiT := V29mkM2 pp11 pp12 pp12 pp22 in
  let Vmat := V29mkM2 v11 v12 v21 v22 in
  let PsiPsiT := V29mkM2 ss11 ss12 ss12 ss22 in
  V29trace2 (V29mul (V29mul (V29mul PhiPhiT Vmat) PsiPsiT) (V29trans Vmat)).

Lemma v29_gram_isometry : forall phi11 phi12 phi13 phi21 phi22 phi23
                                  v11 v12 v21 v22
                                  psi11 psi12 psi21 psi22,
  v29_gram_lhs phi11 phi12 phi13 phi21 phi22 phi23 v11 v12 v21 v22 psi11 psi12 psi21 psi22 =
  v29_gram_rhs phi11 phi12 phi13 phi21 phi22 phi23 v11 v12 v21 v22 psi11 psi12 psi21 psi22.
Proof.
  intros.
  unfold v29_gram_lhs, v29_gram_rhs, V29trace2, V29mul, V29trans.
  simpl.
  ring.
Qed.

Theorem v0029_step10_closed_macro_evolution_and_symmetry :
  forall (B p0 p1 m0 m1 W0 W1 : R)
         (P A Q Rm : V29M2)
         (a11 a12 a21 a22 : R)
         (phi11 phi12 phi13 phi21 phi22 phi23 : R)
         (v11 v12 v21 v22 : R)
         (psi11 psi12 psi21 psi22 : R),
    0 < B ->
    p1 = 1 - p0 ->
    and
      (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
       p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
       =
       p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
       (p0 * m0 + p1 * m1) ^ 2)
      (and
        (V29pnext1B B P A Q Rm = V29pnext2 (1 / B) P A Q Rm)
        (and
          (V29trans P = P ->
           V29trans (V29sub Q Rm) = V29sub Q Rm ->
           V29trans (V29pnext2 (1 / B) P A Q Rm) = V29pnext2 (1 / B) P A Q Rm)
          (and
            (V29pnext2 1 P A Q Rm = V29online P A Q Rm)
            (and
              (a11 + a12 = 1 ->
               a21 + a22 = 1 ->
               and ((a11 * a11 + a12 * a21) + (a11 * a12 + a12 * a22) = 1)
                   ((a21 * a11 + a22 * a21) + (a21 * a12 + a22 * a22) = 1))
              (v29_gram_lhs phi11 phi12 phi13 phi21 phi22 phi23 v11 v12 v21 v22 psi11 psi12 psi21 psi22 =
               v29_gram_rhs phi11 phi12 phi13 phi21 phi22 phi23 v11 v12 v21 v22 psi11 psi12 psi21 psi22))))).
Proof.
  intros B p0 p1 m0 m1 W0 W1 P A Q Rm a11 a12 a21 a22
         phi11 phi12 phi13 phi21 phi22 phi23 v11 v12 v21 v22
         psi11 psi12 psi21 psi22 HB Hp1.
  split.
  - rewrite Hp1. ring.
  - split.
    + apply v29_pnext1B_equiv.
      intro H0. rewrite H0 in HB. lra.
    + split.
      * intros HP HQ. apply v29_pnext2_sym; assumption.
      * split.
        -- apply v29_pnext2_B1.
        -- split.
           ++ intros H1 H2. apply v29_markov_two_step_rows; assumption.
           ++ apply v29_gram_isometry.
Qed.
