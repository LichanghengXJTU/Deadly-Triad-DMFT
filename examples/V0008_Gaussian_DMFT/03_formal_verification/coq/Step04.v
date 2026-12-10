From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.

Open Scope R_scope.

Definition v0008_SGA_compact
    (N : nat) (J : nat -> R) (K : nat -> nat -> R) : R :=
  - (1 / 2) * sumN N (fun i : nat => J i * sumN N (fun j : nat => K i j * J j)).

Definition v0008_SGA_expanded
    (N : nat) (J : nat -> R) (K : nat -> nat -> R) : R :=
  - (1 / 2) * sumN N (fun i : nat => sumN N (fun j : nat => J i * K i j * J j)).

Lemma v0008_step04_bilinear_sum_expansion :
  forall (N : nat) (J : nat -> R) (K : nat -> nat -> R),
    sumN N (fun i : nat => J i * sumN N (fun j : nat => K i j * J j)) =
    sumN N (fun i : nat => sumN N (fun j : nat => J i * K i j * J j)).
Proof.
  intros N J K.
  apply sumN_ext.
  intros i Hi.
  rewrite <- (sumN_scale_l N (J i) (fun j : nat => K i j * J j)).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Theorem v0008_step04_gaussian_bilinear_expansion :
  forall (N : nat) (J : nat -> R) (K : nat -> nat -> R),
    v0008_SGA_compact N J K = v0008_SGA_expanded N J K.
Proof.
  intros N J K.
  unfold v0008_SGA_compact, v0008_SGA_expanded.
  apply (f_equal (fun z : R => - (1 / 2) * z)).
  apply v0008_step04_bilinear_sum_expansion.
Qed.
