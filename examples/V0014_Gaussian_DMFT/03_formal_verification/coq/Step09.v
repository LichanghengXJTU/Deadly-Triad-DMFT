From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0014_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h mD mt Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    0 < h ->
    ( (- (xi ^ 2) / 2)
        + ((- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2))
           + xi ^ 2 / 2)
      = (- (1 / 2)) *
        (((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) )
    /\ ( (- (xi ^ 2) / 2)
           + 2 * ((- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2))
                  + xi ^ 2 / 2)
         = (- (h / (2 * sig_pi ^ 2))) *
             ((xi + (2 * sig_mu / h) * tau) ^ 2)
           + tau ^ 2 / h )
    /\ ( mD ^ 2 * mt ^ 2 + mD ^ 2 * Ctt + Cdd * mt ^ 2 + Cdd * Ctt
           + 4 * mD * mt * Cdt + 2 * Cdt ^ 2
         = (mD ^ 2 + Cdd) * (mt ^ 2 + Ctt)
           + 4 * mD * mt * Cdt + 2 * Cdt ^ 2 ).
Proof.
  intros sig_pi sig_mu tau xi h mD mt Cdd Cdt Ctt Hspi Hsm Hhdef Hhpos.
  replace h with (2 * sig_mu ^ 2 - sig_pi ^ 2) in * by lra.
  assert (Hspi2 : sig_pi ^ 2 <> 0) by (intro H; apply Hspi; nra).
  assert (Hh0 : 2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0) by lra.
  repeat split.
  - field; repeat split; nra.
  - field; repeat split; nra.
  - ring.
Qed.
