From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition S_pair (Olag : R) : R := - Olag.
Definition S_AC (BQ OempLag Source : R) : R := - (1 / 2) * BQ + OempLag + Source.
Definition S_traj (BQ BQEmp Olag OempLag : R) : R := (1 / 2) * (BQ - BQEmp) + (Olag - OempLag).
Definition S_GA (BQEmp Source : R) : R := Source - (1 / 2) * BQEmp.

Theorem v0038_step06_macro_action_three_part_split :
  forall (BQ BQEmp Olag OempLag Source : R),
    S_pair Olag + S_AC BQ OempLag Source + S_traj BQ BQEmp Olag OempLag =
    S_GA BQEmp Source.
Proof.
  intros BQ BQEmp Olag OempLag Source.
  unfold S_pair, S_AC, S_traj, S_GA.
  lra.
Qed.
