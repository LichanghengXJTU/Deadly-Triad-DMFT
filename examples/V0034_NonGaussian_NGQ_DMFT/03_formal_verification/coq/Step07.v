From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0034_ngq_step07_kernel_span_projection :
  forall (N B : nat) (K : nat -> nat -> R) (c V : nat -> R)
         (a Lam Hw Upi : nat -> R),
    (forall i, (i < N)%nat -> V i = sumN N (fun j => K i j * c j)) ->
    (forall b, (b < B)%nat -> a b + Lam b = 0) ->
    (forall b, (b < B)%nat -> Hw b + Upi b = 0) ->
    (forall i, (i < N)%nat -> V i = dot N (fun j => K i j) c) /\
    (forall b, (b < B)%nat -> Lam b = - a b) /\
    sumN B (fun b => (1 / 2) * (a b + Lam b) ^ 2 + (Hw b + Upi b)) = 0.
Proof.
  intros N B K c V a Lam Hw Upi HV Ha HU.
  split.
  - intros i Hi.
    rewrite (HV i Hi).
    unfold dot.
    reflexivity.
  - split.
    + intros b Hb.
      specialize (Ha b Hb).
      lra.
    + transitivity (sumN B (fun _ : nat => 0)).
      * apply sumN_ext.
        intros b Hb.
        specialize (Ha b Hb).
        specialize (HU b Hb).
        rewrite Ha, HU.
        field; lra.
      * apply sumN_zero.
Qed.
