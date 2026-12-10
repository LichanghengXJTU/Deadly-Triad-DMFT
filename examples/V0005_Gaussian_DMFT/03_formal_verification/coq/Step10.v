From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record V5Mat2 : Type := V5mkMat2 {
  v5_11 : R;
  v5_12 : R;
  v5_21 : R;
  v5_22 : R
}.

Definition V5add (X Y : V5Mat2) : V5Mat2 :=
  V5mkMat2 (v5_11 X + v5_11 Y) (v5_12 X + v5_12 Y)
           (v5_21 X + v5_21 Y) (v5_22 X + v5_22 Y).

Definition V5sub (X Y : V5Mat2) : V5Mat2 :=
  V5mkMat2 (v5_11 X - v5_11 Y) (v5_12 X - v5_12 Y)
           (v5_21 X - v5_21 Y) (v5_22 X - v5_22 Y).

Definition V5scale (c : R) (X : V5Mat2) : V5Mat2 :=
  V5mkMat2 (c * v5_11 X) (c * v5_12 X) (c * v5_21 X) (c * v5_22 X).

Definition V5mul (X Y : V5Mat2) : V5Mat2 :=
  V5mkMat2
    (v5_11 X * v5_11 Y + v5_12 X * v5_21 Y)
    (v5_11 X * v5_12 Y + v5_12 X * v5_22 Y)
    (v5_21 X * v5_11 Y + v5_22 X * v5_21 Y)
    (v5_21 X * v5_12 Y + v5_22 X * v5_22 Y).

Definition V5T (X : V5Mat2) : V5Mat2 :=
  V5mkMat2 (v5_11 X) (v5_21 X) (v5_12 X) (v5_22 X).

Definition V5I : V5Mat2 := V5mkMat2 1 0 0 1.

Definition V5sym (X : V5Mat2) : Prop := v5_12 X = v5_21 X.

Definition V5Pnext1 (B : R) (P A Q N : V5Mat2) : V5Mat2 :=
  V5add (V5add (V5add P (V5mul P (V5T A))) (V5mul A P))
        (V5add (V5scale ((B - 1) / B) (V5mul (V5mul A P) (V5T A)))
               (V5scale (1 / B) (V5sub Q N))).

Definition V5Pnext2 (B : R) (P A Q N : V5Mat2) : V5Mat2 :=
  V5add
    (V5mul (V5add V5I A) (V5mul P (V5T (V5add V5I A))))
    (V5scale (1 / B) (V5sub (V5sub Q N) (V5mul (V5mul A P) (V5T A)))).

Definition V5Pnext2_one (P A Q N : V5Mat2) : V5Mat2 :=
  V5add (V5add (V5add P (V5mul P (V5T A))) (V5mul A P)) (V5sub Q N).

Definition V5tr (X : V5Mat2) : R := v5_11 X + v5_22 X.

Definition V5frob_lhs (Phi V Psi : V5Mat2) : R :=
  V5tr (V5mul
          (V5mul (V5T Phi) (V5mul V Psi))
          (V5T (V5mul (V5T Phi) (V5mul V Psi)))).

Definition V5frob_rhs (Phi V Psi : V5Mat2) : R :=
  V5tr (V5mul
          (V5mul
            (V5mul
              (V5mul Phi (V5T Phi)) V)
            (V5mul Psi (V5T Psi)))
          (V5T V)).

Lemma V5Mat2_eq_intro : forall X Y : V5Mat2,
  v5_11 X = v5_11 Y ->
  v5_12 X = v5_12 Y ->
  v5_21 X = v5_21 Y ->
  v5_22 X = v5_22 Y -> X = Y.
Proof.
  intros X Y H11 H12 H21 H22.
  destruct X as [x11 x12 x21 x22].
  destruct Y as [y11 y12 y21 y22].
  simpl in H11, H12, H21, H22.
  subst.
  reflexivity.
Qed.

Lemma V5Pnext_equiv : forall (B : R) (P A Q N : V5Mat2),
  B <> 0 -> V5Pnext1 B P A Q N = V5Pnext2 B P A Q N.
Proof.
  intros B P A Q N HB.
  apply V5Mat2_eq_intro.
  all: unfold V5Pnext1, V5Pnext2, V5add, V5sub, V5scale, V5mul, V5T, V5I;
       simpl; field; assumption.
Qed.

Lemma V5Pnext2_sym : forall (B : R) (P A Q N : V5Mat2),
  B <> 0 -> V5sym P -> V5sym Q -> V5sym N ->
  V5sym (V5Pnext2 B P A Q N).
Proof.
  intros B P A Q N HB HP HQ HN.
  unfold V5sym in *.
  unfold V5Pnext2, V5add, V5sub, V5scale, V5mul, V5T, V5I.
  simpl.
  rewrite HP.
  rewrite HQ.
  rewrite HN.
  field; assumption.
Qed.

Lemma V5Pnext2_B1 : forall (P A Q N : V5Mat2),
  V5Pnext2 1 P A Q N = V5Pnext2_one P A Q N.
Proof.
  intros P A Q N.
  apply V5Mat2_eq_intro.
  all: unfold V5Pnext2, V5Pnext2_one, V5add, V5sub, V5scale, V5mul, V5T, V5I;
       simpl; field; lra.
Qed.

Lemma two_phase_total_covariance : forall p0 m0 m1 W0 W1 : R,
  p0 * (W0 + (m0 - (p0 * m0 + (1 - p0) * m1)) ^ 2) +
  (1 - p0) * (W1 + (m1 - (p0 * m0 + (1 - p0) * m1)) ^ 2) =
  p0 * (W0 + m0 ^ 2) + (1 - p0) * (W1 + m1 ^ 2) -
  (p0 * m0 + (1 - p0) * m1) ^ 2.
Proof.
  intros.
  ring.
Qed.

Lemma markov_bridge_forward_backward : forall c_start h_step i j : R,
  c_start + (i + j) * h_step = (c_start + i * h_step) + j * h_step.
Proof.
  intros.
  ring.
Qed.

Lemma frobenius_gram_isometry_2x2 : forall Phi V Psi : V5Mat2,
  V5frob_lhs Phi V Psi = V5frob_rhs Phi V Psi.
Proof.
  intros Phi V Psi.
  destruct Phi as [f11 f12 f21 f22].
  destruct V as [v11 v12 v21 v22].
  destruct Psi as [g11 g12 g21 g22].
  unfold V5frob_lhs, V5frob_rhs, V5tr, V5mul, V5T.
  simpl.
  ring.
Qed.

Theorem v0005_step10_closed_macro_evolution_and_symmetry :
  forall (B : R) (P A Q N : V5Mat2)
         (p0 m0 m1 W0 W1 c_start h_step i j : R)
         (Phi V Psi : V5Mat2),
    B <> 0 ->
    V5Pnext1 B P A Q N = V5Pnext2 B P A Q N /\
    (V5sym P -> V5sym Q -> V5sym N -> V5sym (V5Pnext2 B P A Q N)) /\
    V5Pnext2 1 P A Q N = V5Pnext2_one P A Q N /\
    (p0 * (W0 + (m0 - (p0 * m0 + (1 - p0) * m1)) ^ 2) +
     (1 - p0) * (W1 + (m1 - (p0 * m0 + (1 - p0) * m1)) ^ 2) =
     p0 * (W0 + m0 ^ 2) + (1 - p0) * (W1 + m1 ^ 2) -
     (p0 * m0 + (1 - p0) * m1) ^ 2) /\
    (c_start + (i + j) * h_step = (c_start + i * h_step) + j * h_step) /\
    (V5frob_lhs Phi V Psi = V5frob_rhs Phi V Psi).
Proof.
  intros B P A Q N p0 m0 m1 W0 W1 c_start h_step i j Phi V Psi HB.
  repeat split.
  - apply V5Pnext_equiv. exact HB.
  - intros HP HQ HN. apply V5Pnext2_sym; assumption.
  - apply V5Pnext2_B1.
  - apply two_phase_total_covariance.
  - apply markov_bridge_forward_backward.
  - apply frobenius_gram_isometry_2x2.
Qed.
