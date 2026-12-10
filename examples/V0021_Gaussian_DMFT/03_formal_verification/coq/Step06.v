From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0021_S_pair (LambdaO : R) : R := LambdaO.

Definition v0021_S_AC (Phi LambdaO Ohat ShX : R) : R :=
  - (1 / 2) * Phi - LambdaO + Ohat + ShX.

Definition v0021_S_traj_total (B Kin Ohat ShX : R) : R :=
  Kin - (1 / B) * (B * Ohat) - (1 / B) * (B * ShX).

Definition v0021_S_macro (B Phi LambdaO Ohat ShX Kin : R) : R :=
  v0021_S_pair LambdaO +
  v0021_S_AC Phi LambdaO Ohat ShX +
  v0021_S_traj_total B Kin Ohat ShX.

Theorem v0021_step06_macro_action_three_part_split :
  forall (B Phi LambdaO Ohat ShX Kin : R),
    0 < B ->
    v0021_S_macro B Phi LambdaO Ohat ShX Kin = Kin - (1 / 2) * Phi.
Proof.
  intros B Phi LambdaO Ohat ShX Kin HB.
  unfold v0021_S_macro, v0021_S_pair, v0021_S_AC, v0021_S_traj_total.
  field; lra.
Qed.
