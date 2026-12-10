From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0021_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    h <> 0 ->
    (
      - (xi ^ 2) / 2 +
      2 * ( - ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2 )
      =
      - (h / (2 * sig_pi ^ 2)) *
        (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h
    ) /\
    (
      (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
      =
      mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 +
      (Cdd * Ctt + 2 * Cdt ^ 2) + 4 * mD * mtau * Cdt
    ).
Proof.
  intros sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt Hpi Hh Hhne.
  repeat split.
  - rewrite Hh.
    rewrite Hh in Hhne.
    field; repeat split; nra.
  - ring.
Qed.
