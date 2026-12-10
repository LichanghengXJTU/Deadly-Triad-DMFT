From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition tr_gram (n : nat) (A : nat -> nat -> R) : R :=
  sumN n (fun i => sumN n (fun j => A i j * A i j)).

Definition tr_cross (n : nat) (A B : nat -> nat -> R) : R :=
  sumN n (fun i => sumN n (fun j => A i j * B i j)).

Lemma sumN_scale_square :
  forall (n : nat) (c : R) (f : nat -> R),
    sumN n (fun i => (c * f i) * (c * f i)) =
    c ^ 2 * sumN n (fun i => f i * f i).
Proof.
  intros n c f.
  assert (Hext :
    sumN n (fun i => (c * f i) * (c * f i)) =
    sumN n (fun i => c ^ 2 * (f i * f i))).
  { apply sumN_ext.
    intros i Hi.
    ring. }
  rewrite Hext.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Lemma sumN_scale_cross :
  forall (n : nat) (c d : R) (f g : nat -> R),
    sumN n (fun i => (c * f i) * (d * g i)) =
    c * d * sumN n (fun i => f i * g i).
Proof.
  intros n c d f g.
  assert (Hext :
    sumN n (fun i => (c * f i) * (d * g i)) =
    sumN n (fun i => (c * d) * (f i * g i))).
  { apply sumN_ext.
    intros i Hi.
    ring. }
  rewrite Hext.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Lemma tr_gram_scale :
  forall (n : nat) (c : R) (A : nat -> nat -> R),
    tr_gram n (fun i j => c * A i j) = c ^ 2 * tr_gram n A.
Proof.
  intros n c A.
  unfold tr_gram.
  assert (Hinner : forall i, (i < n)%nat ->
    sumN n (fun j => (c * A i j) * (c * A i j)) =
    c ^ 2 * sumN n (fun j => A i j * A i j)).
  { intros i Hi.
    apply sumN_scale_square. }
  assert (Hext :
    sumN n (fun i => sumN n (fun j => (c * A i j) * (c * A i j))) =
    sumN n (fun i => c ^ 2 * sumN n (fun j => A i j * A i j))).
  { apply sumN_ext.
    intros i Hi.
    apply Hinner.
    exact Hi. }
  rewrite Hext.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Lemma tr_cross_scale :
  forall (n : nat) (c d : R) (A B : nat -> nat -> R),
    tr_cross n (fun i j => c * A i j) (fun i j => d * B i j) =
    c * d * tr_cross n A B.
Proof.
  intros n c d A B.
  unfold tr_cross.
  assert (Hinner : forall i, (i < n)%nat ->
    sumN n (fun j => (c * A i j) * (d * B i j)) =
    (c * d) * sumN n (fun j => A i j * B i j)).
  { intros i Hi.
    apply sumN_scale_cross. }
  assert (Hext :
    sumN n (fun i => sumN n (fun j => (c * A i j) * (d * B i j))) =
    sumN n (fun i => (c * d) * sumN n (fun j => A i j * B i j))).
  { apply sumN_ext.
    intros i Hi.
    apply Hinner.
    exact Hi. }
  rewrite Hext.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Definition QwwGram (n : nat) (kc : R) (H : nat -> nat -> R) : R :=
  tr_gram n (fun i j => kc * H i j).

Definition QwwTrace (n : nat) (kc : R) (H : nat -> nat -> R) : R :=
  kc ^ 2 * tr_gram n H.

Definition QppGram (n : nat) (ka : R) (U : nat -> nat -> R) : R :=
  tr_gram n (fun i j => ka * U i j).

Definition QppTrace (n : nat) (ka : R) (U : nat -> nat -> R) : R :=
  ka ^ 2 * tr_gram n U.

Definition QwpGram (n : nat) (kc ka : R)
    (H U : nat -> nat -> R) : R :=
  tr_cross n (fun i j => kc * H i j) (fun i j => ka * U i j).

Definition QwpTrace (n : nat) (kc ka : R)
    (H U : nat -> nat -> R) : R :=
  kc * ka * tr_cross n H U.

Theorem v0032_ngq_step05_trace_Q_parameters :
  forall (n : nat) (kc ka : R)
         (H U : nat -> nat -> R),
    QwwGram n kc H = QwwTrace n kc H /\
    QppGram n ka U = QppTrace n ka U /\
    QwpGram n kc ka H U = QwpTrace n kc ka H U /\
    ((QwwGram n kc H - QwwTrace n kc H) +
     (QppGram n ka U - QppTrace n ka U) +
     (QwpGram n kc ka H U - QwpTrace n kc ka H U) = 0).
Proof.
  intros n kc ka H U.
  assert (Hww : QwwGram n kc H = QwwTrace n kc H).
  { unfold QwwGram, QwwTrace.
    apply tr_gram_scale. }
  assert (Hpp : QppGram n ka U = QppTrace n ka U).
  { unfold QppGram, QppTrace.
    apply tr_gram_scale. }
  assert (Hwp : QwpGram n kc ka H U = QwpTrace n kc ka H U).
  { unfold QwpGram, QwpTrace.
    apply tr_cross_scale. }
  repeat split.
  - exact Hww.
  - exact Hpp.
  - exact Hwp.
  - rewrite Hww. rewrite Hpp. rewrite Hwp. ring.
Qed.
