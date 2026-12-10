From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0018_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi Cdd Cdt Ctt mD mtau : R),
    sig_pi <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    ((- (xi ^ 2) / 2) +
       2 * ((- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)) +
            (xi ^ 2 / 2))
       = (- ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
             (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
           (tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2))) /\
    ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
       4 * mD * mtau * Cdt + 2 * Cdt ^ 2
       = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt +
         4 * mD * mtau * Cdt + 2 * Cdt ^ 2).
Proof.
  intros sig_pi sig_mu tau xi Cdd Cdt Ctt mD mtau Hpi Hh.
  split.
  - assert (Hpi_sq : sig_pi ^ 2 <> 0).
    { intro Hs. apply Hpi. nra. }
    assert (H2pi : 2 * sig_pi ^ 2 <> 0).
    { intro Hs. apply Hpi_sq. nra. }
    assert (Hprod : (2 * sig_pi ^ 2) * (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0).
    { intro Hzero.
      apply Rmult_integral in Hzero.
      destruct Hzero as [H1 | H2].
      - apply H2pi. exact H1.
      - apply Hh. exact H2. }
    field; try assumption; nra.
  - ring.
Qed.
