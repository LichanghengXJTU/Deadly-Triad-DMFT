From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Fixpoint add_iter (n : nat) (c : R) (h : nat -> R) : R :=
  match n with
  | O => c
  | S k => add_iter k c h + h k
  end.

Fixpoint sum_iter (n : nat) (h : nat -> R) : R :=
  match n with
  | O => 0
  | S k => sum_iter k h + h k
  end.

Lemma add_iter_sum :
  forall (n : nat) (c : R) (h : nat -> R),
    add_iter n c h = c + sum_iter n h.
Proof.
  intros n c h.
  induction n as [| k IHk].
  - simpl. ring.
  - simpl. rewrite IHk. ring.
Qed.

Definition cov_form1 (p ap paT apaT q bb B : R) : R :=
  p + ap + paT + (1 / B) * (q - bb) + ((B - 1) / B) * apaT.

Definition cov_form2 (p ap paT apaT q bb B : R) : R :=
  p + ap + paT + apaT + (1 / B) * (q - bb - apaT).

Lemma step10_cov_equiv :
  forall p ap paT apaT q bb B : R,
    B <> 0 ->
    cov_form1 p ap paT apaT q bb B = cov_form2 p ap paT apaT q bb B.
Proof.
  intros p ap paT apaT q bb B Hnonzero.
  unfold cov_form1, cov_form2.
  assert (Hk : (B - 1) / B = 1 - 1 / B)
    by (field; exact Hnonzero).
  rewrite Hk.
  ring.
Qed.

Definition pnext12
    (B p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 : R) : R :=
  p12 + (a11 * p12 + a12 * p22) + (p11 * a21 + p12 * a22)
      + (1 / B) * (q12 - b1 * b2)
      + ((B - 1) / B) *
        ((a11 * p11 + a12 * p12) * a21 +
         (a11 * p12 + a12 * p22) * a22).

Definition pnext21
    (B p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 : R) : R :=
  p12 + (a21 * p11 + a22 * p12) + (p12 * a11 + p22 * a12)
      + (1 / B) * (q12 - b1 * b2)
      + ((B - 1) / B) *
        ((a21 * p11 + a22 * p12) * a11 +
         (a21 * p12 + a22 * p22) * a12).

Lemma step10_cov_sym :
  forall B p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 : R,
    B <> 0 ->
    pnext12 B p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 =
    pnext21 B p11 p12 p22 a11 a12 a21 a22 q12 b1 b2.
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 Hnonzero.
  unfold pnext12, pnext21.
  assert (Hk : (B - 1) / B = 1 - 1 / B)
    by (field; exact Hnonzero).
  rewrite Hk.
  ring.
Qed.

Lemma step10_total_cov :
  forall p0 p1 m0 m1 W0 W1 cbar : R,
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
    p1 * (W1 + (m1 - cbar) * (m1 - cbar))
    =
    p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) - cbar * cbar.
Proof.
  intros p0 p1 m0 m1 W0 W1 cbar Hsum Hcbar.
  assert (Hp1 : p1 = 1 - p0) by lra.
  rewrite Hcbar, Hp1.
  ring.
Qed.

Definition frob2_lhs
    (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  (f11 * v11 + f21 * v21) * (f11 * v11 + f21 * v21) +
  (f11 * v12 + f21 * v22) * (f11 * v12 + f21 * v22) +
  (f12 * v11 + f22 * v21) * (f12 * v11 + f22 * v21) +
  (f12 * v12 + f22 * v22) * (f12 * v12 + f22 * v22).

Definition frob2_rhs
    (f11 f12 f21 f22 v11 v12 v21 v22 : R) : R :=
  (f11 * f11 + f12 * f12) * (v11 * v11 + v12 * v12) +
  (f11 * f21 + f12 * f22) * (v21 * v11 + v22 * v12) +
  (f21 * f11 + f22 * f12) * (v11 * v21 + v12 * v22) +
  (f21 * f21 + f22 * f22) * (v21 * v21 + v22 * v22).

Lemma step10_frob2 :
  forall f11 f12 f21 f22 v11 v12 v21 v22 : R,
    frob2_lhs f11 f12 f21 f22 v11 v12 v21 v22 =
    frob2_rhs f11 f12 f21 f22 v11 v12 v21 v22.
Proof.
  intros f11 f12 f21 f22 v11 v12 v21 v22.
  unfold frob2_lhs, frob2_rhs.
  ring.
Qed.

Theorem v0004_step10_closed_macro_evolution_and_symmetry :
  forall (p ap paT apaT q bb Bcov : R)
         (p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 Bsym : R)
         (p0 p1 m0 m1 W0 W1 cbar : R)
         (f11 f12 f21 f22 v11 v12 v21 v22 : R)
         (Bn : nat) (c_start : R) (h_step : nat -> nat -> R)
         (i j : nat),
    Bcov <> 0 ->
    Bsym <> 0 ->
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    (cov_form1 p ap paT apaT q bb Bcov =
     cov_form2 p ap paT apaT q bb Bcov)
    /\
    (pnext12 Bsym p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 =
     pnext21 Bsym p11 p12 p22 a11 a12 a21 a22 q12 b1 b2)
    /\
    (p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
     p1 * (W1 + (m1 - cbar) * (m1 - cbar))
     =
     p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) - cbar * cbar)
    /\
    (frob2_lhs f11 f12 f21 f22 v11 v12 v21 v22 =
     frob2_rhs f11 f12 f21 f22 v11 v12 v21 v22)
    /\
    (add_iter Bn c_start (fun k => h_step k i) =
       c_start + sum_iter Bn (fun k => h_step k i)
     /\
     add_iter Bn c_start (fun k => h_step k j) =
       c_start + sum_iter Bn (fun k => h_step k j)).
Proof.
  intros p ap paT apaT q bb Bcov
         p11 p12 p22 a11 a12 a21 a22 q12 b1 b2 Bsym
         p0 p1 m0 m1 W0 W1 cbar
         f11 f12 f21 f22 v11 v12 v21 v22
         Bn c_start h_step i j
         HBcov HBsym Hsum Hcbar.
  repeat split.
  - apply step10_cov_equiv; exact HBcov.
  - apply step10_cov_sym; exact HBsym.
  - apply step10_total_cov; assumption.
  - apply step10_frob2.
  - apply add_iter_sum.
  - apply add_iter_sum.
Qed.
