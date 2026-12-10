From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0007_step06_macro_action_three_part_split :
  forall (N B : nat) (c : R) (lam Oloc : nat -> R) (Ohat : nat -> nat -> R)
         (spair sac straj_sum skin sga_sum rterm : R),
    (0 < B)%nat ->
    spair = c * sumN N (fun n => lam n * Oloc n) ->
    rterm = (c * sumN B (fun b => sumN N (fun n => lam n * Ohat b n))) / INR B ->
    sac = skin - spair + rterm ->
    straj_sum = sga_sum - skin - rterm ->
    spair + sac + straj_sum = sga_sum.
Proof.
  intros N B c lam Oloc Ohat spair sac straj_sum skin sga_sum rterm HB Hpair HRterm HAC Htraj.
  rewrite HAC, Htraj.
  ring.
Qed.
