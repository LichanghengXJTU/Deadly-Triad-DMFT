From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record V1S10Mat : Type := V1S10Mk {
  V1S10_11 : R;
  V1S10_12 : R;
  V1S10_21 : R;
  V1S10_22 : R
}.

Definition V1S10_add (X Y : V1S10Mat) : V1S10Mat :=
  V1S10Mk
    (V1S10_11 X + V1S10_11 Y)
    (V1S10_12 X + V1S10_12 Y)
    (V1S10_21 X + V1S10_21 Y)
    (V1S10_22 X + V1S10_22 Y).

Definition V1S10_sub (X Y : V1S10Mat) : V1S10Mat :=
  V1S10Mk
    (V1S10_11 X - V1S10_11 Y)
    (V1S10_12 X - V1S10_12 Y)
    (V1S10_21 X - V1S10_21 Y)
    (V1S10_22 X - V1S10_22 Y).

Definition V1S10_scale (c : R) (X : V1S10Mat) : V1S10Mat :=
  V1S10Mk
    (c * V1S10_11 X)
    (c * V1S10_12 X)
    (c * V1S10_21 X)
    (c * V1S10_22 X).

Definition V1S10_mul (X Y : V1S10Mat) : V1S10Mat :=
  V1S10Mk
    (V1S10_11 X * V1S10_11 Y + V1S10_12 X * V1S10_21 Y)
    (V1S10_11 X * V1S10_12 Y + V1S10_12 X * V1S10_22 Y)
    (V1S10_21 X * V1S10_11 Y + V1S10_22 X * V1S10_21 Y)
    (V1S10_21 X * V1S10_12 Y + V1S10_22 X * V1S10_22 Y).

Definition V1S10_transpose (X : V1S10Mat) : V1S10Mat :=
  V1S10Mk
    (V1S10_11 X)
    (V1S10_21 X)
    (V1S10_12 X)
    (V1S10_22 X).

Definition V1S10_I : V1S10Mat := V1S10Mk 1 0 0 1.

Definition V1S10_Pmat (p11 p12 p22 : R) : V1S10Mat :=
  V1S10Mk p11 p12 p12 p22.

Definition V1S10_Amat (a11 a12 a21 a22 : R) : V1S10Mat :=
  V1S10Mk a11 a12 a21 a22.

Definition V1S10_Qmat (q11 q12 q22 : R) : V1S10Mat :=
  V1S10Mk q11 q12 q12 q22.

Definition V1S10_bb (b1 b2 : R) : V1S10Mat :=
  V1S10Mk (b1 * b1) (b1 * b2) (b2 * b1) (b2 * b2).

Definition V1S10_Pform1
    (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R) : V1S10Mat :=
  V1S10_add
    (V1S10_add
      (V1S10_add
        (V1S10_add
          (V1S10_Pmat p11 p12 p22)
          (V1S10_mul
            (V1S10_Pmat p11 p12 p22)
            (V1S10_transpose (V1S10_Amat a11 a12 a21 a22))))
        (V1S10_mul
          (V1S10_Amat a11 a12 a21 a22)
          (V1S10_transpose (V1S10_Pmat p11 p12 p22))))
      (V1S10_scale (1 / B)
        (V1S10_sub
          (V1S10_Qmat q11 q12 q22)
          (V1S10_bb b1 b2))))
    (V1S10_scale ((B - 1) / B)
      (V1S10_mul
        (V1S10_mul
          (V1S10_Amat a11 a12 a21 a22)
          (V1S10_Pmat p11 p12 p22))
        (V1S10_transpose (V1S10_Amat a11 a12 a21 a22)))).

Definition V1S10_Pform2
    (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R) : V1S10Mat :=
  V1S10_add
    (V1S10_mul
      (V1S10_mul
        (V1S10_add V1S10_I (V1S10_Amat a11 a12 a21 a22))
        (V1S10_Pmat p11 p12 p22))
      (V1S10_transpose
        (V1S10_add V1S10_I (V1S10_Amat a11 a12 a21 a22))))
    (V1S10_scale (1 / B)
      (V1S10_sub
        (V1S10_sub
          (V1S10_Qmat q11 q12 q22)
          (V1S10_bb b1 b2))
        (V1S10_mul
          (V1S10_mul
            (V1S10_Amat a11 a12 a21 a22)
            (V1S10_Pmat p11 p12 p22))
          (V1S10_transpose (V1S10_Amat a11 a12 a21 a22))))).

Definition V1S10_online
    (p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R) : V1S10Mat :=
  V1S10_add
    (V1S10_add
      (V1S10_add
        (V1S10_add
          (V1S10_Pmat p11 p12 p22)
          (V1S10_mul
            (V1S10_Pmat p11 p12 p22)
            (V1S10_transpose (V1S10_Amat a11 a12 a21 a22))))
        (V1S10_mul
          (V1S10_Amat a11 a12 a21 a22)
          (V1S10_Pmat p11 p12 p22)))
      (V1S10_Qmat q11 q12 q22))
    (V1S10_scale (-1) (V1S10_bb b1 b2)).

Lemma V1S10_ext : forall X Y : V1S10Mat,
  V1S10_11 X = V1S10_11 Y ->
  V1S10_12 X = V1S10_12 Y ->
  V1S10_21 X = V1S10_21 Y ->
  V1S10_22 X = V1S10_22 Y ->
  X = Y.
Proof.
  intros X Y H11 H12 H21 H22.
  destruct X as [x11 x12 x21 x22].
  destruct Y as [y11 y12 y21 y22].
  simpl in *.
  subst.
  reflexivity.
Qed.

Lemma V1S10_noise_equiv :
  forall B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R,
    B <> 0 ->
    V1S10_Pform1 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 =
    V1S10_Pform2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2.
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 HB.
  unfold V1S10_Pform1, V1S10_Pform2,
         V1S10_Pmat, V1S10_Amat, V1S10_Qmat, V1S10_bb,
         V1S10_add, V1S10_sub, V1S10_scale, V1S10_mul,
         V1S10_transpose, V1S10_I.
  apply V1S10_ext; cbn; field; lra.
Qed.

Lemma V1S10_noise_symmetry :
  forall B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R,
    B <> 0 ->
    V1S10_Pform2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 =
    V1S10_transpose
      (V1S10_Pform2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2).
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 HB.
  unfold V1S10_Pform2, V1S10_transpose,
         V1S10_Pmat, V1S10_Amat, V1S10_Qmat, V1S10_bb,
         V1S10_add, V1S10_sub, V1S10_scale, V1S10_mul, V1S10_I.
  apply V1S10_ext; cbn; field; lra.
Qed.

Lemma V1S10_online_reduction :
  forall p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 : R,
    V1S10_Pform2 1 p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 =
    V1S10_online p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2.
Proof.
  intros p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2.
  unfold V1S10_Pform2, V1S10_online,
         V1S10_Pmat, V1S10_Amat, V1S10_Qmat, V1S10_bb,
         V1S10_add, V1S10_sub, V1S10_scale, V1S10_mul,
         V1S10_transpose, V1S10_I.
  apply V1S10_ext; cbn; field; lra.
Qed.

Definition V1S10_cbar (p0 m0 m1 : R) : R :=
  p0 * m0 + (1 - p0) * m1.

Definition V1S10_covLHS (p0 m0 m1 W0 W1 : R) : R :=
  p0 * (W0 + (m0 - V1S10_cbar p0 m0 m1) * (m0 - V1S10_cbar p0 m0 m1)) +
  (1 - p0) * (W1 + (m1 - V1S10_cbar p0 m0 m1) * (m1 - V1S10_cbar p0 m0 m1)).

Definition V1S10_covRHS (p0 m0 m1 W0 W1 : R) : R :=
  p0 * (W0 + m0 * m0) + (1 - p0) * (W1 + m1 * m1) -
  V1S10_cbar p0 m0 m1 * V1S10_cbar p0 m0 m1.

Lemma V1S10_total_covariance :
  forall p0 m0 m1 W0 W1 : R,
    V1S10_covLHS p0 m0 m1 W0 W1 = V1S10_covRHS p0 m0 m1 W0 W1.
Proof.
  intros p0 m0 m1 W0 W1.
  unfold V1S10_covLHS, V1S10_covRHS, V1S10_cbar.
  ring.
Qed.

Definition V1S10_trace (X : V1S10Mat) : R :=
  V1S10_11 X + V1S10_22 X.

Definition V1S10_pab (Phi V Psi : V1S10Mat) : V1S10Mat :=
  V1S10_mul (V1S10_mul (V1S10_transpose Phi) V) Psi.

Definition V1S10_gram_lhs (Phi V Psi : V1S10Mat) : R :=
  V1S10_trace
    (V1S10_mul
      (V1S10_pab Phi V Psi)
      (V1S10_transpose (V1S10_pab Phi V Psi))).

Definition V1S10_gram_rhs (Phi V Psi : V1S10Mat) : R :=
  V1S10_trace
    (V1S10_mul
      (V1S10_mul
        (V1S10_mul
          (V1S10_mul
            (V1S10_mul Phi (V1S10_transpose Phi))
            V)
          Psi)
        (V1S10_transpose Psi))
      (V1S10_transpose V)).

Lemma V1S10_gram_isometry :
  forall Phi V Psi : V1S10Mat,
    V1S10_gram_lhs Phi V Psi = V1S10_gram_rhs Phi V Psi.
Proof.
  intros Phi V Psi.
  unfold V1S10_gram_lhs, V1S10_gram_rhs, V1S10_pab,
         V1S10_trace, V1S10_mul, V1S10_transpose.
  cbn.
  ring.
Qed.

Lemma V1S10_markov_bridge :
  forall B c h : R,
    c + B * h - (B - 1) * h = c + h.
Proof.
  intros B c h.
  ring.
Qed.

Theorem v0001_step10_closed_macro_evolution_and_symmetry :
  forall (B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2
          p0 m0 m1 W0 W1 c h : R) (Phi V Psi : V1S10Mat),
    B <> 0 ->
    and
      (V1S10_Pform1 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 =
       V1S10_Pform2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2)
      (and
        (V1S10_Pform2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 =
         V1S10_transpose
           (V1S10_Pform2 B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2))
        (and
          (V1S10_Pform2 1 p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2 =
           V1S10_online p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2)
          (and
            (V1S10_covLHS p0 m0 m1 W0 W1 =
             V1S10_covRHS p0 m0 m1 W0 W1)
            (and
              (V1S10_gram_lhs Phi V Psi =
               V1S10_gram_rhs Phi V Psi)
              (c + B * h - (B - 1) * h = c + h))))).
Proof.
  intros B p11 p12 p22 a11 a12 a21 a22 q11 q12 q22 b1 b2
         p0 m0 m1 W0 W1 c h Phi V Psi HB.
  repeat split.
  - apply V1S10_noise_equiv. exact HB.
  - apply V1S10_noise_symmetry. exact HB.
  - apply V1S10_online_reduction.
  - apply V1S10_total_covariance.
  - apply V1S10_gram_isometry.
  - apply V1S10_markov_bridge.
Qed.
