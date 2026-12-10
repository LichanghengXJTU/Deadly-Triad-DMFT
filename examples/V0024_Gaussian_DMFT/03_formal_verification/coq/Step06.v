From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0024_step06_macro_action_three_part_split :
  forall (N B : nat) (F : nat -> R) (Straj : nat -> R)
         (TrO TrOhat S_kin : R),
    TrOhat = TrO ->
    sumN B Straj = S_kin ->
    (- (1/2) * sumN N F + TrO) + (- TrOhat) + sumN B Straj =
    S_kin - (1/2) * sumN N F.
Proof.
  intros N B F Straj TrO TrOhat S_kin Ht Hs.
  rewrite Ht, Hs.
  field; lra.
Qed.
