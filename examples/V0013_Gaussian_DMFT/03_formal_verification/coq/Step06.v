From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Fixpoint batchR (n : nat) : R :=
  match n with
  | O => 0
  | S k => batchR k + 1
  end.

Fixpoint sumBatch (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => sumBatch k f + f k
  end.

Definition Spair (h A L : R) : R := - (h * A) + L.

Definition SAC (L Lx : R) : R := - L + Lx.

Definition SGA (h S_kin A : R) : R := S_kin - h * A.

Lemma sumBatch_affine_var :
  forall (n : nat) (a S : R) (LO : nat -> R),
    sumBatch n (fun b => a * S - a * LO b) =
    batchR n * (a * S) - a * sumBatch n LO.
Proof.
  induction n as [| n IH]; intros a S LO.
  - simpl. ring.
  - simpl. rewrite IH. ring.
Qed.

Lemma macro_three_part_cancel_batch :
  forall (B : nat) (a h S_kin A L : R) (LO : nat -> R),
    batchR B * a = 1 ->
    Spair h A L + SAC L (a * sumBatch B LO) +
      sumBatch B (fun b => a * S_kin - a * LO b) =
    SGA h S_kin A.
Proof.
  intros B a h S_kin A L LO Hba.
  unfold Spair, SAC, SGA.
  rewrite sumBatch_affine_var.
  assert (Hsk : batchR B * (a * S_kin) = S_kin).
  { rewrite <- Rmult_assoc. rewrite Hba. ring. }
  rewrite Hsk.
  ring.
Qed.

Theorem v0013_step06_macro_action_three_part_split :
  forall (B : nat) (a S_kin A L : R) (LO : nat -> R),
    batchR B * a = 1 ->
    Spair (1 / 2) A L + SAC L (a * sumBatch B LO) +
      sumBatch B (fun b => a * S_kin - a * LO b) =
    SGA (1 / 2) S_kin A.
Proof.
  intros B a S_kin A L LO Hba.
  exact (macro_three_part_cancel_batch B a (1 / 2) S_kin A L LO Hba).
Qed.
