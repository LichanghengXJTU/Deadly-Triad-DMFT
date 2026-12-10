From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Definition v0027_lagrange_dot (OP Hhat : CollectiveOP) (L : ConjugateOP) : R :=
  LH_DD L * (H_DD OP - H_DD Hhat) +
  LH_Dtau L * (H_Dtau OP - H_Dtau Hhat) +
  LH_tautau L * (H_tautau OP - H_tautau Hhat) +
  LU_wD L * (U_wD OP - U_wD Hhat) +
  LU_wtau L * (U_wtau OP - U_wtau Hhat) +
  LU_piD L * (U_piD OP - U_piD Hhat) +
  LU_pitau L * (U_pitau OP - U_pitau Hhat) +
  LU_muD L * (U_muD OP - U_muD Hhat) +
  LU_mutau L * (U_mutau OP - U_mutau Hhat) +
  LQ_ww L * (Q_ww OP - Q_ww Hhat) +
  LQ_pipi L * (Q_pipi OP - Q_pipi Hhat) +
  LQ_mumu L * (Q_mumu OP - Q_mumu Hhat) +
  LQ_wpi L * (Q_wpi OP - Q_wpi Hhat) +
  LQ_wmu L * (Q_wmu OP - Q_wmu Hhat) +
  LQ_pimu L * (Q_pimu OP - Q_pimu Hhat).

Definition v0027_S_pair (B : nat) (Q0 : R)
    (OP Hhat : CollectiveOP) (L : ConjugateOP) : R :=
  INR B * Q0 + v0027_lagrange_dot OP Hhat L.

Definition v0027_S_AC (OP Hhat : CollectiveOP) (L : ConjugateOP) : R :=
  - v0027_lagrange_dot OP Hhat L.

Definition v0027_S_traj_single
    (c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB : R) : R :=
  c_w * rho * Dvar * Gw +
  c_pi * rho * Rvar * Gpi +
  c_mu * rho * Rvar * Gmu -
  ln PmuB.

Definition v0027_S_traj_sum (B : nat)
    (c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB : R) : R :=
  sumN B (fun _ : nat =>
    v0027_S_traj_single c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB).

Definition v0027_S_GA_batch (B : nat) (Q0 : R)
    (c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB : R) : R :=
  INR B * Q0 +
  v0027_S_traj_sum B c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB.

Theorem v0027_step06_macro_action_three_part_split :
  forall (B : nat) (Q0 c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB : R)
         (OP Hhat : CollectiveOP) (L : ConjugateOP),
    (0 < B)%nat ->
    v0027_S_pair B Q0 OP Hhat L +
    v0027_S_AC OP Hhat L +
    v0027_S_traj_sum B c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB =
    v0027_S_GA_batch B Q0 c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB.
Proof.
  intros B Q0 c_w c_pi c_mu rho Dvar Rvar Gw Gpi Gmu PmuB OP Hhat L HB.
  unfold v0027_S_pair, v0027_S_AC, v0027_S_GA_batch.
  ring.
Qed.
