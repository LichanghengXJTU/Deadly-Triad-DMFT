From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0011_step06_macro_action_three_part_split :
  forall (B : nat) (Base Traj : nat -> R) (PairQuad LagrangeTerm : R),
    (PairQuad + LagrangeTerm) +
    (sumN B Base - LagrangeTerm - PairQuad) +
    sumN B Traj =
    sumN B (fun b : nat => Base b + Traj b).
Proof.
  intros B Base Traj PairQuad LagrangeTerm.
  rewrite sumN_plus.
  ring.
Qed.
