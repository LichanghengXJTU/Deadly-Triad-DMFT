From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0022_Lag_group (N : nat) (L V : nat -> R) : R :=
  sumN N (fun i => L i * V i).

Definition v0022_Lag_triple (N : nat)
    (LH LU LQ H U Q : nat -> R) : R :=
  v0022_Lag_group N LH H +
  v0022_Lag_group N LU U +
  v0022_Lag_group N LQ Q.

Definition v0022_Lag_total (N : nat)
    (LH LU LQ H U Q : nat -> R) : R :=
  sumN N (fun i => LH i * H i + LU i * U i + LQ i * Q i).

Definition v0022_S_pair (S_GA LagO : R) : R :=
  S_GA + LagO.

Definition v0022_S_AC (LagO LagEmp : R) (B : nat) : R :=
  - LagO + LagEmp / INR B.

Definition v0022_S_traj (LagEmp : R) (B : nat) : R :=
  - (LagEmp / INR B).

Theorem v0022_step06_macro_action_three_part_split :
  forall (N B : nat) (S_GA : R) (LH LU LQ H U Q : nat -> R),
    (0 < B)%nat ->
    and
      (v0022_S_pair S_GA (v0022_Lag_triple N LH LU LQ H U Q) +
         v0022_S_AC (v0022_Lag_triple N LH LU LQ H U Q)
           (v0022_Lag_total N LH LU LQ H U Q) B +
         v0022_S_traj (v0022_Lag_total N LH LU LQ H U Q) B = S_GA)
      (v0022_Lag_total N LH LU LQ H U Q =
         v0022_Lag_triple N LH LU LQ H U Q).
Proof.
  intros N B S_GA LH LU LQ H U Q HB.
  split.
  - unfold v0022_S_pair, v0022_S_AC, v0022_S_traj.
    set (Z := v0022_Lag_total N LH LU LQ H U Q / INR B).
    ring.
  - unfold v0022_Lag_total, v0022_Lag_triple, v0022_Lag_group.
    rewrite sumN_plus.
    rewrite sumN_plus.
    reflexivity.
Qed.
