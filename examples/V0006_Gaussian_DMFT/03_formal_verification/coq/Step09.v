From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0006_step09_tilted_gaussian_and_wick_moments :
  forall (sig_mu sig_pi tau xi mD mtau Cdd Cdt Ctt : R),
    sig_mu <> 0 ->
    sig_pi <> 0 ->
    2 * sig_mu^2 - sig_pi^2 <> 0 ->
    (
      - (xi^2 / 2) +
      (- ((tau + sig_mu * xi)^2 / (2 * sig_pi^2)) + xi^2 / 2)
      =
      - ((1/2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu))^2)
    ) /\
    (
      - (xi^2 / 2) +
      2 * (- ((tau + sig_mu * xi)^2 / (2 * sig_pi^2)) + xi^2 / 2)
      =
      - ((2 * sig_mu^2 - sig_pi^2) / (2 * sig_pi^2)) *
        (xi + (2 * sig_mu / (2 * sig_mu^2 - sig_pi^2)) * tau)^2
      + tau^2 / (2 * sig_mu^2 - sig_pi^2)
    ) /\
    (
      (mD^2 + Cdd) * (mtau^2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt^2
      =
      mD^2 * mtau^2 + Cdd * mtau^2 + mD^2 * Ctt + Cdd * Ctt +
        2 * Cdt^2 + 4 * mD * mtau * Cdt
    ).
Proof.
  intros sig_mu sig_pi tau xi mD mtau Cdd Cdt Ctt Hmu Hpi Hh.
  repeat split.
  - assert (Hrew : (sig_mu / sig_pi) * (xi + tau / sig_mu)
                   = (tau + sig_mu * xi) / sig_pi).
    { field; lra. }
    rewrite Hrew.
    field; nra.
  - field; nra.
  - ring.
Qed.
