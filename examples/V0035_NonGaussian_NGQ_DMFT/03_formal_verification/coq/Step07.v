From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0035_ngq_step07_kernel_span_projection :
  forall (Nb Bbatch Ndim : nat) (F : R) (w phi : nat -> R),
    INR Bbatch * sqrt (INR Ndim) <> 0 ->
    dot Nb
      (fun j : nat => phi j / (INR Bbatch * sqrt (INR Ndim)))
      (fun j : nat => F * w j)
    = F * dot Nb phi w / (INR Bbatch * sqrt (INR Ndim)).
Proof.
  intros Nb Bbatch Ndim F w phi HD.
  assert (Hgen : forall D : R, D <> 0 ->
      dot Nb (fun j : nat => phi j / D) (fun j : nat => F * w j)
      = F * dot Nb phi w / D).
  { intros D HDn.
    unfold dot.
    assert (Hpt : forall j : nat, (j < Nb)%nat ->
        (phi j / D) * (F * w j)
        = (F / D) * (phi j * w j)).
    { intros j Hj.
      field; exact HDn. }
    rewrite (sumN_ext Nb
      (fun j : nat => (phi j / D) * (F * w j))
      (fun j : nat => (F / D) * (phi j * w j)) Hpt).
    rewrite sumN_scale_l.
    field; exact HDn. }
  exact (Hgen (INR Bbatch * sqrt (INR Ndim)) HD).
Qed.
