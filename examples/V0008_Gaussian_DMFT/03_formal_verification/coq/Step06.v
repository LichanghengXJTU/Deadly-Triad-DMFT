From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0008_K
    (KH KU KQ H U Q : nat -> R) (n : nat) : R :=
  (1 / 2) * KH n * H n + KU n * U n + (1 / 2) * KQ n * Q n.

Definition v0008_L
    (LH LU LQ H U Q : nat -> R) (n : nat) : R :=
  LH n * H n + 2 * LU n * U n + LQ n * Q n.

Theorem v0008_step06_macro_action_three_part_split :
  forall (N : nat) (B : R)
         (KH KU KQ LH LU LQ H U Q SGA Xhat X h F : nat -> R),
    B <> 0 ->
    (forall n : nat, X n = h n * F n) ->
    sumN N (fun n : nat =>
              v0008_L LH LU LQ H U Q n -
              B * v0008_K KH KU KQ H U Q n)
    + (- (1 / B) * sumN N (fun n : nat =>
                             B * v0008_L LH LU LQ H U Q n)
       + sumN N (fun n : nat => Xhat n * (X n - h n * F n)))
    + sumN N (fun n : nat =>
                SGA n + B * v0008_K KH KU KQ H U Q n)
    = sumN N SGA.
Proof.
  intros N B KH KU KQ LH LU LQ H U Q SGA Xhat X h F HB HX.
  assert (HZ : sumN N (fun n : nat => Xhat n * (X n - h n * F n)) = 0).
  { assert (Hex : forall i : nat, (i < N)%nat ->
                   Xhat i * (X i - h i * F i) = 0).
    { intros i Hi. rewrite (HX i). ring. }
    rewrite (sumN_ext N
      (fun n : nat => Xhat n * (X n - h n * F n))
      (fun _ : nat => 0) Hex).
    apply sumN_zero. }
  rewrite sumN_minus.
  rewrite sumN_plus.
  repeat rewrite sumN_scale_l.
  rewrite HZ.
  set (sL := sumN N (fun n : nat => v0008_L LH LU LQ H U Q n)).
  set (sK := sumN N (fun n : nat => v0008_K KH KU KQ H U Q n)).
  set (sG := sumN N SGA).
  replace (- (1 / B) * (B * sL)) with (- sL) by (field; exact HB).
  ring.
Qed.
