From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record V8Mat2 := {
  v8_11 : R;
  v8_12 : R;
  v8_21 : R;
  v8_22 : R
}.

Definition v8_transpose (M : V8Mat2) : V8Mat2 :=
  {| v8_11 := v8_11 M; v8_12 := v8_21 M; v8_21 := v8_12 M; v8_22 := v8_22 M |}.

Definition v8_add (M N : V8Mat2) : V8Mat2 :=
  {| v8_11 := v8_11 M + v8_11 N;
     v8_12 := v8_12 M + v8_12 N;
     v8_21 := v8_21 M + v8_21 N;
     v8_22 := v8_22 M + v8_22 N |}.

Definition v8_sub (M N : V8Mat2) : V8Mat2 :=
  {| v8_11 := v8_11 M - v8_11 N;
     v8_12 := v8_12 M - v8_12 N;
     v8_21 := v8_21 M - v8_21 N;
     v8_22 := v8_22 M - v8_22 N |}.

Definition v8_mul (M N : V8Mat2) : V8Mat2 :=
  {| v8_11 := v8_11 M * v8_11 N + v8_12 M * v8_21 N;
     v8_12 := v8_11 M * v8_12 N + v8_12 M * v8_22 N;
     v8_21 := v8_21 M * v8_11 N + v8_22 M * v8_21 N;
     v8_22 := v8_21 M * v8_12 N + v8_22 M * v8_22 N |}.

Definition v8_scale (c : R) (M : V8Mat2) : V8Mat2 :=
  {| v8_11 := c * v8_11 M;
     v8_12 := c * v8_12 M;
     v8_21 := c * v8_21 M;
     v8_22 := c * v8_22 M |}.

Definition v8_outer (x y : R) : V8Mat2 :=
  {| v8_11 := x * x;
     v8_12 := x * y;
     v8_21 := y * x;
     v8_22 := y * y |}.

Definition v8_id : V8Mat2 :=
  {| v8_11 := 1; v8_12 := 0; v8_21 := 0; v8_22 := 1 |}.

Definition v8_trace (M : V8Mat2) : R := v8_11 M + v8_22 M.

Definition v8_frob2 (M : V8Mat2) : R := v8_trace (v8_mul M (v8_transpose M)).

Definition v8_symmetric (M : V8Mat2) : Prop := v8_12 M = v8_21 M.

Definition v8_conj5 (A B C D E : Prop) : Prop :=
  and A (and B (and C (and D E))).

Definition v8_Pnext1 (P A Q : V8Mat2) (b1 b2 B : R) : V8Mat2 :=
  v8_add
    (v8_add
      (v8_add
        (v8_add P (v8_mul P (v8_transpose A)))
        (v8_mul A (v8_transpose P)))
      (v8_scale (1 / B) (v8_sub Q (v8_outer b1 b2))))
    (v8_scale ((B - 1) / B)
      (v8_mul (v8_mul A P) (v8_transpose A))).

Definition v8_Pnext2 (P A Q : V8Mat2) (b1 b2 B : R) : V8Mat2 :=
  v8_add
    (v8_mul (v8_mul (v8_add v8_id A) P) (v8_transpose (v8_add v8_id A)))
    (v8_scale (1 / B)
      (v8_sub (v8_sub Q (v8_outer b1 b2))
        (v8_mul (v8_mul A P) (v8_transpose A)))).

Definition v8_gram (Phi V Psi : V8Mat2) : V8Mat2 :=
  v8_mul (v8_mul (v8_transpose Phi) V) Psi.

Fixpoint v8_bridge (B : nat) (c h : R) {struct B} : R :=
  match B with
  | O => c
  | S k => v8_bridge k c h + h
  end.

Lemma v8_mat2_ext : forall a11 a12 a21 a22 b11 b12 b21 b22 : R,
  a11 = b11 -> a12 = b12 -> a21 = b21 -> a22 = b22 ->
  {| v8_11 := a11; v8_12 := a12; v8_21 := a21; v8_22 := a22 |} =
  {| v8_11 := b11; v8_12 := b12; v8_21 := b21; v8_22 := b22 |}.
Proof.
  intros a11 a12 a21 a22 b11 b12 b21 b22 H11 H12 H21 H22.
  subst b11.
  subst b12.
  subst b21.
  subst b22.
  reflexivity.
Qed.

Lemma v8_scale_coef : forall B : R, B <> 0 -> (B - 1) / B = 1 - 1 / B.
Proof.
  intros B HB.
  unfold Rdiv.
  replace ((B - 1) * / B) with (B * / B - 1 * / B) by ring.
  rewrite Rinv_r by exact HB.
  ring.
Qed.

Lemma v8_pnext_equiv : forall (P A Q : V8Mat2) (b1 b2 B : R),
  B <> 0 -> v8_symmetric P ->
  v8_Pnext1 P A Q b1 b2 B = v8_Pnext2 P A Q b1 b2 B.
Proof.
  intros P A Q b1 b2 B HB HP.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  unfold v8_symmetric in HP.
  simpl in HP.
  subst p12.
  unfold v8_Pnext1, v8_Pnext2.
  unfold v8_add, v8_sub, v8_mul, v8_scale, v8_outer, v8_transpose, v8_id.
  simpl.
  apply v8_mat2_ext.
  all: try rewrite (v8_scale_coef B HB).
  all: ring.
Qed.

Lemma v8_pnext2_sym : forall (P A Q : V8Mat2) (b1 b2 B : R),
  v8_symmetric P -> v8_symmetric Q ->
  v8_12 (v8_Pnext2 P A Q b1 b2 B) =
  v8_21 (v8_Pnext2 P A Q b1 b2 B).
Proof.
  intros P A Q b1 b2 B HP HQ.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  unfold v8_symmetric in HP, HQ.
  simpl in HP, HQ.
  subst p12.
  subst q12.
  unfold v8_Pnext2.
  unfold v8_add, v8_sub, v8_mul, v8_scale, v8_outer, v8_transpose, v8_id.
  simpl.
  ring.
Qed.

Lemma v8_covariance_law : forall p0 p1 m0 m1 W0 W1 cbar : R,
  p0 + p1 = 1 ->
  cbar = p0 * m0 + p1 * m1 ->
  p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
    p1 * (W1 + (m1 - cbar) * (m1 - cbar)) =
  p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) - cbar * cbar.
Proof.
  intros p0 p1 m0 m1 W0 W1 cbar Hsum Hcbar.
  subst cbar.
  replace p1 with (1 - p0) by lra.
  ring.
Qed.

Lemma v8_bridge_forward : forall (B : nat) (c h : R),
  v8_bridge B c h = c + v8_bridge B 0 h.
Proof.
  intros B c h.
  induction B as [| k IH]; simpl.
  - ring.
  - rewrite IH.
    ring.
Qed.

Lemma v8_bridge_forward_backward : forall (B : nat) (c h : R),
  v8_bridge B c h - v8_bridge B 0 h = c.
Proof.
  intros B c h.
  rewrite (v8_bridge_forward B c h).
  ring.
Qed.

Lemma v8_frob_gram_isometry : forall Phi V Psi : V8Mat2,
  v8_frob2 (v8_gram Phi V Psi) =
  v8_trace
    (v8_mul
      (v8_mul
        (v8_mul (v8_mul Phi (v8_transpose Phi)) V)
        (v8_mul Psi (v8_transpose Psi)))
      (v8_transpose V)).
Proof.
  intros Phi V Psi.
  destruct Phi as [a b c d].
  destruct V as [e f g h].
  destruct Psi as [i j k l].
  unfold v8_frob2, v8_gram, v8_trace, v8_mul, v8_transpose.
  simpl.
  ring.
Qed.

Theorem v0008_step10_closed_macro_evolution_and_symmetry :
  forall (P A Q : V8Mat2) (b1 b2 B : R)
         (p0 p1 m0 m1 W0 W1 cbar : R)
         (Bnat : nat) (c_start h_step : R)
         (Phi V Psi : V8Mat2),
    B <> 0 ->
    v8_symmetric P ->
    v8_symmetric Q ->
    p0 + p1 = 1 ->
    cbar = p0 * m0 + p1 * m1 ->
    v8_conj5
      (v8_Pnext1 P A Q b1 b2 B = v8_Pnext2 P A Q b1 b2 B)
      (v8_12 (v8_Pnext2 P A Q b1 b2 B) =
       v8_21 (v8_Pnext2 P A Q b1 b2 B))
      (p0 * (W0 + (m0 - cbar) * (m0 - cbar)) +
         p1 * (W1 + (m1 - cbar) * (m1 - cbar)) =
       p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) - cbar * cbar)
      (v8_bridge Bnat c_start h_step - v8_bridge Bnat 0 h_step = c_start)
      (v8_frob2 (v8_gram Phi V Psi) =
       v8_trace
         (v8_mul
           (v8_mul
             (v8_mul (v8_mul Phi (v8_transpose Phi)) V)
             (v8_mul Psi (v8_transpose Psi)))
           (v8_transpose V))).
Proof.
  intros P A Q b1 b2 B p0 p1 m0 m1 W0 W1 cbar Bnat c_start h_step Phi V Psi
         HB HP HQ Hsum Hcbar.
  unfold v8_conj5.
  repeat split.
  - apply v8_pnext_equiv; assumption.
  - apply v8_pnext2_sym; assumption.
  - apply v8_covariance_law; assumption.
  - apply v8_bridge_forward_backward.
  - apply v8_frob_gram_isometry.
Qed.
