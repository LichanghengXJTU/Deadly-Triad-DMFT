From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Definition DMat (m n : nat) : Type := nat -> nat -> R.

Definition Dtranspose {m n : nat} (A : DMat m n) : DMat n m :=
  fun i j => A j i.

Definition Dmmul {l m n : nat} (A : DMat l m) (B : DMat m n) : DMat l n :=
  fun i j => sumN m (fun k => A i k * B k j).

Definition Dmtrace {n : nat} (A : DMat n n) : R :=
  sumN n (fun i => A i i).

Definition Dfrob {m n : nat} (A B : DMat m n) : R :=
  sumN m (fun i => sumN n (fun j => A i j * B i j)).

Lemma cramer_weight_sum3 :
  forall a b c : R,
    a + b + c <> 0 ->
    a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1.
Proof.
  intros a b c H.
  field; try assumption; lra.
Qed.

Lemma cramer_extreme_value_weight_norm :
  forall n i1 i2 i3 : R,
    exp (- (n * i1)) /
      (exp (- (n * i1)) + exp (- (n * i2)) + exp (- (n * i3))) +
    exp (- (n * i2)) /
      (exp (- (n * i1)) + exp (- (n * i2)) + exp (- (n * i3))) +
    exp (- (n * i3)) /
      (exp (- (n * i1)) + exp (- (n * i2)) + exp (- (n * i3))) = 1.
Proof.
  intros n i1 i2 i3.
  apply cramer_weight_sum3.
  apply Rgt_not_eq.
  pose proof (exp_pos (- (n * i1))) as E1.
  pose proof (exp_pos (- (n * i2))) as E2.
  pose proof (exp_pos (- (n * i3))) as E3.
  lra.
Qed.

Lemma horizon_scale_identity :
  forall I2 : R, I2 <> 0 -> I2 * (ln 3 / I2) = ln 3.
Proof.
  intros I2 H.
  field; try assumption; lra.
Qed.

Lemma rect_gram_frobenius_isometry :
  forall (K : DMat 2 2) (M1 : DMat 2 3)
         (Kpsi : DMat 3 3) (M2 : DMat 2 3),
    Dfrob (Dmmul K M1) (Dmmul M2 (Dtranspose Kpsi)) =
    Dmtrace (Dmmul (Dmmul (Dmmul K M1) Kpsi) (Dtranspose M2)).
Proof.
  intros K M1 Kpsi M2.
  unfold Dfrob, Dmmul, Dmtrace, Dtranspose.
  cbn [sumN].
  ring.
Qed.

Theorem v0025_ngq_step11_cramer_quenched_and_gram_isometry :
  (forall n i1 i2 i3 : R,
    exp (- (n * i1)) /
      (exp (- (n * i1)) + exp (- (n * i2)) + exp (- (n * i3))) +
    exp (- (n * i2)) /
      (exp (- (n * i1)) + exp (- (n * i2)) + exp (- (n * i3))) +
    exp (- (n * i3)) /
      (exp (- (n * i1)) + exp (- (n * i2)) + exp (- (n * i3))) = 1) /\
  (forall I2 : R, I2 <> 0 -> I2 * (ln 3 / I2) = ln 3) /\
  (forall (K : DMat 2 2) (M1 : DMat 2 3)
          (Kpsi : DMat 3 3) (M2 : DMat 2 3),
    Dfrob (Dmmul K M1) (Dmmul M2 (Dtranspose Kpsi)) =
    Dmtrace (Dmmul (Dmmul (Dmmul K M1) Kpsi) (Dtranspose M2))).
Proof.
  repeat split.
  - apply cramer_extreme_value_weight_norm.
  - apply horizon_scale_identity.
  - apply rect_gram_frobenius_isometry.
Qed.
