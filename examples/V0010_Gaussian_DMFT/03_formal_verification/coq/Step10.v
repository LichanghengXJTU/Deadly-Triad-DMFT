From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record v10_M2 := v10_mkM2 {
  v10_m11 : R;
  v10_m12 : R;
  v10_m21 : R;
  v10_m22 : R
}.

Record v10_V2 := v10_mkV2 {
  v10_v1 : R;
  v10_v2 : R
}.

Definition v10_M2_add (X Y : v10_M2) : v10_M2 :=
  v10_mkM2 (v10_m11 X + v10_m11 Y)
           (v10_m12 X + v10_m12 Y)
           (v10_m21 X + v10_m21 Y)
           (v10_m22 X + v10_m22 Y).

Definition v10_M2_sub (X Y : v10_M2) : v10_M2 :=
  v10_mkM2 (v10_m11 X - v10_m11 Y)
           (v10_m12 X - v10_m12 Y)
           (v10_m21 X - v10_m21 Y)
           (v10_m22 X - v10_m22 Y).

Definition v10_M2_mul (X Y : v10_M2) : v10_M2 :=
  v10_mkM2 (v10_m11 X * v10_m11 Y + v10_m12 X * v10_m21 Y)
           (v10_m11 X * v10_m12 Y + v10_m12 X * v10_m22 Y)
           (v10_m21 X * v10_m11 Y + v10_m22 X * v10_m21 Y)
           (v10_m21 X * v10_m12 Y + v10_m22 X * v10_m22 Y).

Definition v10_M2_trans (X : v10_M2) : v10_M2 :=
  v10_mkM2 (v10_m11 X) (v10_m21 X) (v10_m12 X) (v10_m22 X).

Definition v10_M2_scale (c : R) (X : v10_M2) : v10_M2 :=
  v10_mkM2 (c * v10_m11 X) (c * v10_m12 X)
           (c * v10_m21 X) (c * v10_m22 X).

Definition v10_M2_trace (X : v10_M2) : R :=
  v10_m11 X + v10_m22 X.

Definition v10_M2_I : v10_M2 := v10_mkM2 1 0 0 1.

Definition v10_outer (b : v10_V2) : v10_M2 :=
  v10_mkM2 (v10_v1 b * v10_v1 b)
           (v10_v1 b * v10_v2 b)
           (v10_v2 b * v10_v1 b)
           (v10_v2 b * v10_v2 b).

Definition v10_M2_sym (X : v10_M2) : Prop :=
  v10_m12 X = v10_m21 X.

Definition v10_APA (A P : v10_M2) : v10_M2 :=
  v10_M2_mul (v10_M2_mul A P) (v10_M2_trans A).

Definition v10_Pnext1 (B : R) (P A Q : v10_M2) (b : v10_V2) : v10_M2 :=
  v10_M2_add
    (v10_M2_add
       (v10_M2_add P (v10_M2_mul P (v10_M2_trans A)))
       (v10_M2_mul A P))
    (v10_M2_add
       (v10_M2_scale (1 / B) (v10_M2_sub Q (v10_outer b)))
       (v10_M2_scale ((B - 1) / B) (v10_APA A P))).

Definition v10_Pnext2 (B : R) (P A Q : v10_M2) (b : v10_V2) : v10_M2 :=
  v10_M2_add
    (v10_M2_mul
       (v10_M2_mul (v10_M2_add v10_M2_I A) P)
       (v10_M2_trans (v10_M2_add v10_M2_I A)))
    (v10_M2_scale (1 / B)
       (v10_M2_sub (v10_M2_sub Q (v10_outer b)) (v10_APA A P))).

Lemma v10_M2_eq_intro : forall a b c d e f g h : R,
  a = e -> b = f -> c = g -> d = h ->
  v10_mkM2 a b c d = v10_mkM2 e f g h.
Proof.
  intros a b c d e f g h H1 H2 H3 H4.
  subst a. subst b. subst c. subst d.
  reflexivity.
Qed.

Lemma v10_Pnext_equiv : forall (B : R) (P A Q : v10_M2) (b : v10_V2),
  B <> 0 -> v10_Pnext1 B P A Q b = v10_Pnext2 B P A Q b.
Proof.
  intros B P A Q b hB.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct b as [b1 b2].
  unfold v10_Pnext1, v10_Pnext2, v10_M2_add, v10_M2_sub, v10_M2_mul,
         v10_M2_trans, v10_M2_scale, v10_M2_I, v10_outer, v10_APA.
  simpl.
  apply v10_M2_eq_intro.
  all: field; lra.
Qed.

Lemma v10_Pnext_sym : forall (B : R) (P A Q : v10_M2) (b : v10_V2),
  B <> 0 -> v10_M2_sym P -> v10_M2_sym Q ->
  v10_M2_sym (v10_Pnext2 B P A Q b).
Proof.
  intros B P A Q b hB hP hQ.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct b as [b1 b2].
  unfold v10_M2_sym in hP, hQ.
  simpl in hP, hQ.
  subst p21.
  subst q21.
  unfold v10_M2_sym.
  unfold v10_Pnext2, v10_M2_add, v10_M2_sub, v10_M2_mul,
         v10_M2_trans, v10_M2_scale, v10_M2_I, v10_outer, v10_APA.
  simpl.
  field; lra.
Qed.

Lemma v10_total_covariance : forall p0 p1 m0 m1 w0 w1 cbar : R,
  p0 + p1 = 1 ->
  cbar = p0 * m0 + p1 * m1 ->
  p0 * (w0 + (m0 - cbar) * (m0 - cbar))
  + p1 * (w1 + (m1 - cbar) * (m1 - cbar))
  = p0 * (w0 + m0 * m0) + p1 * (w1 + m1 * m1) - cbar * cbar.
Proof.
  intros p0 p1 m0 m1 w0 w1 cbar hsum hcbar.
  subst cbar.
  assert (Hp1 : p1 = 1 - p0) by lra.
  rewrite Hp1.
  ring.
Qed.

Fixpoint v10_natR (n : nat) : R :=
  match n with
  | O => 0
  | S k => v10_natR k + 1
  end.

Fixpoint v10_sum_to (n : nat) (f : nat -> R) {struct n} : R :=
  match n with
  | O => 0
  | S k => v10_sum_to k f + f k
  end.

Lemma v10_sum_to_ext : forall (n : nat) (f g : nat -> R),
  (forall j, f j = g j) -> v10_sum_to n f = v10_sum_to n g.
Proof.
  intros n.
  induction n as [|k IH].
  - intros f g H. simpl. reflexivity.
  - intros f g H. simpl. rewrite (IH f g H). rewrite (H k). reflexivity.
Qed.

Lemma v10_sum_to_sub : forall (n : nat) (f g : nat -> R),
  v10_sum_to n (fun j => f j - g j) = v10_sum_to n f - v10_sum_to n g.
Proof.
  intros n.
  induction n as [|k IH].
  - intros f g. simpl. ring.
  - intros f g. simpl. rewrite (IH f g). ring.
Qed.

Lemma v10_sum_to_const : forall (n : nat) (c : R),
  v10_sum_to n (fun _ => c) = v10_natR n * c.
Proof.
  intros n.
  induction n as [|k IH].
  - intros c. simpl. ring.
  - intros c. simpl. rewrite (IH c). simpl. ring.
Qed.

Lemma v10_markov_bridge : forall (B : nat) (c_start h_step : R),
  v10_sum_to B (fun j => c_start + v10_natR (S j) * h_step)
  - v10_sum_to B (fun j => c_start + v10_natR j * h_step)
  = v10_natR B * h_step.
Proof.
  intros B c_start h_step.
  rewrite <- (v10_sum_to_sub B
    (fun j => c_start + v10_natR (S j) * h_step)
    (fun j => c_start + v10_natR j * h_step)).
  transitivity (v10_sum_to B (fun _ : nat => h_step)).
  - apply v10_sum_to_ext. intro j. simpl. ring.
  - apply v10_sum_to_const.
Qed.

Definition v10_gram_lhs (Phi V Psi : v10_M2) : R :=
  let Pab := v10_M2_mul (v10_M2_mul (v10_M2_trans Phi) V) Psi in
  v10_M2_trace (v10_M2_mul Pab (v10_M2_trans Pab)).

Definition v10_gram_rhs (Phi V Psi : v10_M2) : R :=
  v10_M2_trace
    (v10_M2_mul
       (v10_M2_mul
          (v10_M2_mul
             (v10_M2_mul Phi (v10_M2_trans Phi)) V)
          (v10_M2_mul Psi (v10_M2_trans Psi)))
       (v10_M2_trans V)).

Lemma v10_gram_isometry : forall Phi V Psi : v10_M2,
  v10_gram_lhs Phi V Psi = v10_gram_rhs Phi V Psi.
Proof.
  intros Phi V Psi.
  destruct Phi as [p11 p12 p21 p22].
  destruct V as [v11 v12 v21 v22].
  destruct Psi as [s11 s12 s21 s22].
  unfold v10_gram_lhs, v10_gram_rhs, v10_M2_trace,
         v10_M2_mul, v10_M2_trans.
  simpl.
  ring.
Qed.

Theorem v0010_step10_closed_macro_evolution_and_symmetry :
  forall (B : R) (P A Q : v10_M2) (b : v10_V2)
         (p0 p1 m0 m1 w0 w1 cbar : R)
         (Phi V Psi : v10_M2)
         (Bnat : nat) (c_start h_step : R),
    B <> 0 ->
    v10_M2_sym P ->
    v10_M2_sym Q ->
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    ( v10_Pnext1 B P A Q b = v10_Pnext2 B P A Q b
      /\ v10_M2_sym (v10_Pnext2 B P A Q b)
      /\ p0 * (w0 + (m0 - cbar) * (m0 - cbar))
           + p1 * (w1 + (m1 - cbar) * (m1 - cbar))
         = p0 * (w0 + m0 * m0) + p1 * (w1 + m1 * m1)
           - cbar * cbar
      /\ ( v10_sum_to Bnat
             (fun j => c_start + v10_natR (S j) * h_step)
           - v10_sum_to Bnat
             (fun j => c_start + v10_natR j * h_step)
           = v10_natR Bnat * h_step )
      /\ v10_gram_lhs Phi V Psi = v10_gram_rhs Phi V Psi ).
Proof.
  intros B P A Q b p0 p1 m0 m1 w0 w1 cbar Phi V Psi Bnat c_start h_step
         hB hPsym hQsym hsum hcbar.
  repeat split.
  - apply v10_Pnext_equiv. exact hB.
  - apply v10_Pnext_sym; assumption.
  - apply v10_total_covariance; assumption.
  - apply v10_markov_bridge.
  - apply v10_gram_isometry.
Qed.
