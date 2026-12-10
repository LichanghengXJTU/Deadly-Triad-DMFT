From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0035_ngq_step06_weighted_macro_split :
  forall (B : nat) (S_pair S_AC : R)
         (w S_GA C : nat -> R),
    sumN B w = S_pair ->
    sumN B C = S_AC ->
    S_pair + S_AC
      + sumN B (fun b => S_GA b - w b - C b)
    = sumN B S_GA.
Proof.
  intros B S_pair S_AC w S_GA C Hpair Hac.
  rewrite <- Hpair.
  rewrite <- Hac.
  rewrite (sumN_minus B (fun b => S_GA b - w b) C).
  rewrite (sumN_minus B S_GA w).
  ring.
Qed.
