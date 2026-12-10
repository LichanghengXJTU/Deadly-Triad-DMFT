From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0039_step06_macro_action_three_part_split :
  forall (N B : nat) (Q_pair Q_diff S_aux : R)
         (Lag : nat -> R) (Straj : nat -> R),
    (- Q_pair + sumN N Lag)
    + (S_aux - Q_diff - sumN N Lag)
    + sumN B Straj
    =
    - Q_pair - Q_diff + S_aux + sumN B Straj.
Proof.
  intros.
  ring.
Qed.
