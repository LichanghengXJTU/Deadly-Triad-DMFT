From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Fixpoint sumB (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => f k + sumB k f
  end.

Fixpoint natR (n : nat) : R :=
  match n with
  | O => 0
  | S k => natR k + 1
  end.

Definition V0004_Spair (L : R) : R := (1 / 2) * L.

Definition V0004_SAC (G Gbar L : R) : R :=
  (1 / 2) * L - (G - Gbar).

Definition V0004_Straj (B Skin J Gbar L : R) : R :=
  Skin + ((1 / B) * J - (1 / B) * (Gbar + L)).

Definition V0004_SGA (Skin G J : R) : R := Skin - G + J.

Lemma natR_nonneg : forall n : nat, 0 <= natR n.
Proof.
  induction n as [| n IH].
  - simpl. lra.
  - simpl. lra.
Qed.

Lemma natR_pos_of_gt0 : forall n : nat, (0 < n)%nat -> 0 < natR n.
Proof.
  intros n hn.
  destruct n as [| k].
  - inversion hn.
  - simpl. pose proof (natR_nonneg k). lra.
Qed.

Lemma sumB_add_const :
  forall (n : nat) (f : nat -> R) (c : R),
    sumB n (fun i => f i + c) = sumB n f + natR n * c.
Proof.
  induction n as [| n IH]; intros f c.
  - simpl. ring.
  - simpl. rewrite IH. ring.
Qed.

Lemma sumB_traj_expand :
  forall (n : nat) (Kin : nat -> R) (B J Gbar L : R),
    sumB n (fun b => V0004_Straj B (Kin b) J Gbar L) =
    sumB n Kin + natR n * ((1 / B) * J - (1 / B) * (Gbar + L)).
Proof.
  intros.
  unfold V0004_Straj.
  apply sumB_add_const.
Qed.

Lemma sumB_traj_closed :
  forall (n : nat) (Kin : nat -> R) (J Gbar L : R),
    (0 < n)%nat ->
    sumB n (fun b => V0004_Straj (natR n) (Kin b) J Gbar L) =
    sumB n Kin + J - (Gbar + L).
Proof.
  intros n Kin J Gbar L hn.
  rewrite sumB_traj_expand.
  assert (Hn_pos : 0 < natR n) by (apply natR_pos_of_gt0; exact hn).
  assert (Hn_neq : natR n <> 0) by lra.
  replace (natR n * ((1 / natR n) * J - (1 / natR n) * (Gbar + L)))
    with (J - (Gbar + L)) by (field; lra).
  ring.
Qed.

Theorem v0004_step06_macro_action_three_part_split :
  forall (B : nat) (Kin : nat -> R) (G Gbar J L : R),
    (0 < B)%nat ->
    V0004_Spair L + V0004_SAC G Gbar L +
    sumB B (fun b => V0004_Straj (natR B) (Kin b) J Gbar L) =
    V0004_SGA (sumB B Kin) G J.
Proof.
  intros B Kin G Gbar J L hB.
  rewrite (sumB_traj_closed B Kin J Gbar L hB).
  unfold V0004_Spair, V0004_SAC, V0004_SGA.
  field; lra.
Qed.
