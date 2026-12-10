From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition nc10_zbar (p1 p2 : R) (z1 z2 : Vec) : Vec :=
  fun i => p1 * z1 i + p2 * z2 i.

Definition nc10_dbar (p1 p2 : R) (d1 d2 : Vec) : Vec :=
  fun i => p1 * d1 i + p2 * d2 i.

Definition nc10_za (p1 p2 : R) (z1 z2 : Vec) : Vec :=
  fun i => z1 i - nc10_zbar p1 p2 z1 z2 i.

Definition nc10_zb (p1 p2 : R) (z1 z2 : Vec) : Vec :=
  fun i => z2 i - nc10_zbar p1 p2 z1 z2 i.

Definition nc10_da (p1 p2 : R) (d1 d2 : Vec) : Vec :=
  fun i => d1 i - nc10_dbar p1 p2 d1 d2 i.

Definition nc10_db (p1 p2 : R) (d1 d2 : Vec) : Vec :=
  fun i => d2 i - nc10_dbar p1 p2 d1 d2 i.

Definition nc10_SigZZ (p1 p2 : R) (z1 z2 : Vec) : nat -> nat -> R :=
  fun i j =>
    p1 * (nc10_za p1 p2 z1 z2 i * nc10_za p1 p2 z1 z2 j) +
    p2 * (nc10_zb p1 p2 z1 z2 i * nc10_zb p1 p2 z1 z2 j).

Definition nc10_SigDD (p1 p2 : R) (d1 d2 : Vec) : nat -> nat -> R :=
  fun i j =>
    p1 * (nc10_da p1 p2 d1 d2 i * nc10_da p1 p2 d1 d2 j) +
    p2 * (nc10_db p1 p2 d1 d2 i * nc10_db p1 p2 d1 d2 j).

Definition nc10_C (p1 p2 : R) (z1 z2 d1 d2 : Vec) : nat -> nat -> R :=
  fun i j =>
    p1 * (nc10_za p1 p2 z1 z2 i * nc10_da p1 p2 d1 d2 j) +
    p2 * (nc10_zb p1 p2 z1 z2 i * nc10_db p1 p2 d1 d2 j).

Definition nc10_Ctr (p1 p2 : R) (z1 z2 d1 d2 : Vec) : nat -> nat -> R :=
  fun i j =>
    p1 * (nc10_da p1 p2 d1 d2 i * nc10_za p1 p2 z1 z2 j) +
    p2 * (nc10_db p1 p2 d1 d2 i * nc10_zb p1 p2 z1 z2 j).

Definition nc10_SigNext (p1 p2 : R) (z1 z2 d1 d2 : Vec) : nat -> nat -> R :=
  fun i j =>
    p1 * ((nc10_za p1 p2 z1 z2 i + nc10_da p1 p2 d1 d2 i) *
          (nc10_za p1 p2 z1 z2 j + nc10_da p1 p2 d1 d2 j)) +
    p2 * ((nc10_zb p1 p2 z1 z2 i + nc10_db p1 p2 d1 d2 i) *
          (nc10_zb p1 p2 z1 z2 j + nc10_db p1 p2 d1 d2 j)).

Theorem v0020_ngq_step10_frechet_covariance_evolution :
  forall (p1 p2 : R) (z1 z2 d1 d2 : Vec) (i j : nat),
    nc10_SigNext p1 p2 z1 z2 d1 d2 i j =
    nc10_SigZZ p1 p2 z1 z2 i j +
    nc10_C p1 p2 z1 z2 d1 d2 i j +
    nc10_Ctr p1 p2 z1 z2 d1 d2 i j +
    nc10_SigDD p1 p2 d1 d2 i j.
Proof.
  intros p1 p2 z1 z2 d1 d2 i j.
  unfold nc10_SigNext, nc10_SigZZ, nc10_C, nc10_Ctr, nc10_SigDD,
         nc10_za, nc10_zb, nc10_da, nc10_db, nc10_zbar, nc10_dbar.
  ring.
Qed.
