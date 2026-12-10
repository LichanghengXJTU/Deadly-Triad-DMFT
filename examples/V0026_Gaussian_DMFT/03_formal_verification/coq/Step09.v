From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0026_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu h tau xi mD mtau Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    0 < h ->
    sig_pi ^ 2 = 2 * sig_mu ^ 2 - h ->
    ( - (xi ^ 2 / 2) +
      2 * ( - ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2)
      = - (h / (2 * sig_pi ^ 2)) *
          (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h )
    /\
    ( (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
      4 * mD * mtau * Cdt + 2 * Cdt ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt +
        Cdd * mtau ^ 2 + Cdd * Ctt +
        4 * mD * mtau * Cdt + 2 * Cdt ^ 2 ).
Proof.
  intros sig_pi sig_mu h tau xi mD mtau Cdd Cdt Ctt Hsp Hh Hsig.
  split.
  - replace h with (2 * sig_mu ^ 2 - sig_pi ^ 2) by lra.
    assert (Hh0 : h <> 0).
    { lra. }
    assert (Hden : 2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0).
    { intro H0. apply Hh0. lra. }
    assert (Hsp2 : sig_pi ^ 2 <> 0).
    { intro H0. apply Hsp. nra. }
    assert (H2sp2 : 2 * sig_pi ^ 2 <> 0).
    { intro H0. apply Hsp2. lra. }
    field; try lra; try assumption; try nra; ring.
  - ring.
Qed.
