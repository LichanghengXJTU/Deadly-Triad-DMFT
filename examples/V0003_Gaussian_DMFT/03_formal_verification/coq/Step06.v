From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0003_S_pair (LG Lam : R) : R := LG + Lam.
Definition v0003_S_AC (LG LamX : R) : R := - LG - LamX.
Definition v0003_S_traj_total (LGX LamX Lam : R) : R := LGX + LamX - Lam.
Definition v0003_S_GA (LGX : R) : R := LGX.

Theorem v0003_step06_macro_action_three_part_split :
  forall (N B : nat) (LG Lam LamX : nat -> R) (LGXb : nat -> nat -> R),
    sumN N
      (fun n =>
         v0003_S_pair (LG n) (Lam n) +
         v0003_S_AC (LG n) (LamX n) +
         v0003_S_traj_total (sumN B (fun b => LGXb b n)) (LamX n) (Lam n))
    =
    sumN N
      (fun n => v0003_S_GA (sumN B (fun b => LGXb b n))).
Proof.
  intros N B LG Lam LamX LGXb.
  apply sumN_ext.
  intros n Hn.
  unfold v0003_S_pair, v0003_S_AC, v0003_S_traj_total, v0003_S_GA.
  ring.
Qed.
