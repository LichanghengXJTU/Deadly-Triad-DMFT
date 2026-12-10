From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0001_step06_macro_action_three_part_split :
  forall (N B : nat) (Sint Lag : nat -> R) (LagHat_b : nat -> nat -> R)
         (Skin_b : nat -> R),
    sumN N (fun n => Sint n + Lag n)
    + sumN N (fun n => - Lag n + sumN B (fun b => LagHat_b n b))
    + sumN B (fun b => Skin_b b - sumN N (fun n => LagHat_b n b))
    = sumN B Skin_b + sumN N Sint.
Proof.
  intros N B Sint Lag LagHat_b Skin_b.
  repeat rewrite sumN_plus.
  rewrite sumN_minus.
  rewrite (sumN_comm B N (fun b n => LagHat_b n b)).
  replace (sumN N (fun n => - Lag n)) with (sumN N (fun n => (-1) * Lag n))
    by (apply sumN_ext; intros i Hi; ring).
  rewrite (sumN_scale_l N (-1) Lag).
  ring.
Qed.
