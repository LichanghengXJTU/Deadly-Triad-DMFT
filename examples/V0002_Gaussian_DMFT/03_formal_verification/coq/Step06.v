From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0002_step06_macro_action_three_part_split :
  forall (N : nat)
         (H U Q LH LU LQ LHhat LUhat LQhat : nat -> R)
         (StrajSum : R),
    let trO := sumN N H + sumN N U + sumN N Q in
    let LamO := sumN N LH + sumN N LU + sumN N LQ in
    let LamOhat := sumN N LHhat + sumN N LUhat + sumN N LQhat in
    let SGA := StrajSum - (1/2) * trO in
    ((- (1/2)) * trO + LamO + (- LamOhat) + StrajSum
      = SGA + (LamO - LamOhat))
    /\
    ((- (1/2)) * trO + LamO + (- LamO) + StrajSum = SGA).
Proof.
  intros N H U Q LH LU LQ LHhat LUhat LQhat StrajSum.
  simpl.
  repeat split.
  - lra.
  - lra.
Qed.
