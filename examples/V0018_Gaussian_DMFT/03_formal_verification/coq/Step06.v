From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Fixpoint sumN (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => sumN k f + f k
  end.

Lemma sumN_plus : forall (n : nat) (f g : nat -> R),
  sumN n (fun i => f i + g i) = sumN n f + sumN n g.
Proof.
  induction n as [| n IH]; intros f g; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Definition Smacro_pair (N : nat) (lam : nat -> R) : R :=
  sumN N lam.

Definition Smacro_AC (N B : nat) (lam : nat -> R)
  (XhatX Hbil Ubil Qbil : nat -> nat -> R) : R :=
  - sumN N lam +
    sumN B (fun b =>
      sumN N (fun n =>
        XhatX n b - (1 / 2) * (Hbil n b + 2 * Ubil n b + Qbil n b))).

Definition Smacro_traj (N : nat)
  (Sact Jn Fn : nat -> nat -> R) (b : nat) : R :=
  sumN N (fun n => Sact n b + (1 / 2) * (Jn n b + Fn n b)).

Definition Smacro_GA (N : nat)
  (XhatX Hbil Ubil Qbil Sact Jn Fn : nat -> nat -> R)
  (b : nat) : R :=
  Smacro_traj N Sact Jn Fn b +
  sumN N (fun n =>
    XhatX n b - (1 / 2) * (Hbil n b + 2 * Ubil n b + Qbil n b)).

Definition Smacro_total (N B : nat) (lam : nat -> R)
  (XhatX Hbil Ubil Qbil Sact Jn Fn : nat -> nat -> R) : R :=
  Smacro_pair N lam + Smacro_AC N B lam XhatX Hbil Ubil Qbil +
  sumN B (fun b => Smacro_traj N Sact Jn Fn b).

Theorem v0018_step06_macro_action_three_part_split :
  forall (N B : nat) (lam : nat -> R)
         (XhatX Hbil Ubil Qbil Sact Jn Fn : nat -> nat -> R),
    Smacro_total N B lam XhatX Hbil Ubil Qbil Sact Jn Fn =
    sumN B (fun b => Smacro_GA N XhatX Hbil Ubil Qbil Sact Jn Fn b).
Proof.
  intros N B lam XhatX Hbil Ubil Qbil Sact Jn Fn.
  unfold Smacro_total, Smacro_pair, Smacro_AC, Smacro_GA.
  assert (Hsum :
    sumN B (fun b : nat =>
      Smacro_traj N Sact Jn Fn b +
      sumN N (fun n : nat =>
        XhatX n b - (1 / 2) * (Hbil n b + 2 * Ubil n b + Qbil n b))) =
    sumN B (fun b : nat => Smacro_traj N Sact Jn Fn b) +
    sumN B (fun b : nat =>
      sumN N (fun n : nat =>
        XhatX n b - (1 / 2) * (Hbil n b + 2 * Ubil n b + Qbil n b)))).
  { apply sumN_plus. }
  rewrite Hsum.
  ring.
Qed.
