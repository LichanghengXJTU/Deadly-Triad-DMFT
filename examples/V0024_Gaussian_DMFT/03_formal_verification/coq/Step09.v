From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0024_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h mD mt Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    0 < h ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    (- xi ^ 2 / 2 +
       2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) +
            xi ^ 2 / 2)
     =
     - (h / (2 * sig_pi ^ 2)) *
         (xi + (2 * sig_mu / h) * tau) ^ 2 +
       tau ^ 2 / h)
    /\
    (mD ^ 2 * mt ^ 2 + mD ^ 2 * Ctt + Cdd * mt ^ 2 + Cdd * Ctt +
       4 * mD * mt * Cdt + 2 * Cdt ^ 2
     =
     (mD ^ 2 + Cdd) * (mt ^ 2 + Ctt) +
       4 * mD * mt * Cdt + 2 * Cdt ^ 2).
Proof.
  intros sig_pi sig_mu tau xi h mD mt Cdd Cdt Ctt Hpi Hhpos Hh.
  split.
  - subst h.
    field; repeat split; try assumption; nra.
  - ring.
Qed.
