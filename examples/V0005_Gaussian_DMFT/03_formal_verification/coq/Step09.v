From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0005_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    h <> 0 ->
    0 < h ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    ( - (xi ^ 2 / 2) +
        ( - ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2)
      = - ((1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) )
    /\
    ( - (xi ^ 2 / 2) +
        2 * ( - ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2)
      = - ((h / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / h) * tau) ^ 2) + tau ^ 2 / h )
    /\
    (forall (mD mtau Cdd Cdt Ctt : R),
       mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
         + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
       = (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt)
         + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2).
Proof.
  intros sig_pi sig_mu tau xi h Hspi Hsm Hh Hhpos Hhdef.
  repeat split.
  - assert (Hspi2 : sig_pi ^ 2 <> 0) by (intro H; apply Hspi; nra).
    assert (Hsm2 : sig_mu ^ 2 <> 0) by (intro H; apply Hsm; nra).
    field; nra.
  - subst h.
    assert (Hspi2 : sig_pi ^ 2 <> 0) by (intro H; apply Hspi; nra).
    field; nra.
  - intros mD mtau Cdd Cdt Ctt.
    ring.
Qed.
