From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0010_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi mD mtau Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    ((- xi ^ 2 / 2 + (- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2))
       = - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2)
    /\ ((- xi ^ 2 / 2 + 2 * (- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2))
       = - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
         + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2))
    /\ ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
        = (mD * mtau + Cdt) ^ 2 + 2 * mD * mtau * Cdt + Cdt ^ 2
          + Cdd * (mtau ^ 2 + Ctt) + mD ^ 2 * Ctt).
Proof.
  intros sig_pi sig_mu tau xi mD mtau Cdd Cdt Ctt Hsp Hsm Hh.
  repeat split.
  - field; repeat split; nra.
  - field; repeat split; nra.
  - ring.
Qed.
