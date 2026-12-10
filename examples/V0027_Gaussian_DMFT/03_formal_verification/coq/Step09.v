From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0027_step09_tilted_gaussian_and_wick_moments :
  (forall sig_pi sig_mu tau xi : R,
      sig_pi <> 0 ->
      2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
      ((- (xi ^ 2)) / 2) +
        2 * ((((- ((tau + sig_mu * xi) ^ 2)) / (2 * sig_pi ^ 2))) +
             ((xi ^ 2) / 2))
      =
      ((- ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
         (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
      + ((tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2))) /\
  (forall mD mtau Cdd Cdt Ctt : R,
      mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
        + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
      =
      (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt)
        + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2).
Proof.
  split.
  - intros sig_pi sig_mu tau xi Hsig Hh.
    assert (Hspi2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
    assert (H2spi2 : 2 * sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
    field;
      try exact Hsig;
      try exact Hh;
      try exact Hspi2;
      try exact H2spi2;
      try (intro H; apply Hsig; nra);
      try (intro H; apply Hh; nra);
      try lra;
      try ring.
  - intros mD mtau Cdd Cdt Ctt.
    ring.
Qed.
