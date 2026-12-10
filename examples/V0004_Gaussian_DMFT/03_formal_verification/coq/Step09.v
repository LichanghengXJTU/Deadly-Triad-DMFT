From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Lemma v0004_step09_completion_square_first :
  forall sig_pi sig_mu tau xi : R,
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    - xi^2 / 2 + (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + xi^2 / 2)
    = - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu))^2.
Proof.
  intros sig_pi sig_mu tau xi Hpi Hmu.
  field; nra.
Qed.

Lemma v0004_step09_completion_square_second :
  forall sig_pi sig_mu tau xi h : R,
    sig_pi <> 0 ->
    h <> 0 ->
    h = 2 * sig_mu^2 - sig_pi^2 ->
    - xi^2 / 2 + 2 * (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + xi^2 / 2)
    = - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + tau^2 / h.
Proof.
  intros sig_pi sig_mu tau xi h Hpi Hh Hdef.
  subst h.
  field; nra.
Qed.

Lemma v0004_step09_wick_2d_moments :
  forall mD mtau Cdd Cdt Ctt : R,
    (mD^2 + Cdd) * (mtau^2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt^2
    = mD^2 * mtau^2 + mD^2 * Ctt + Cdd * mtau^2 + Cdd * Ctt
      + 4 * mD * mtau * Cdt + 2 * Cdt^2.
Proof.
  intros mD mtau Cdd Cdt Ctt.
  ring.
Qed.

Theorem v0004_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    h <> 0 ->
    h = 2 * sig_mu^2 - sig_pi^2 ->
    ( - xi^2 / 2 + (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + xi^2 / 2)
      = - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu))^2 )
    /\
    ( - xi^2 / 2 + 2 * (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + xi^2 / 2)
      = - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + tau^2 / h )
    /\
    ( (mD^2 + Cdd) * (mtau^2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt^2
      = mD^2 * mtau^2 + mD^2 * Ctt + Cdd * mtau^2 + Cdd * Ctt
        + 4 * mD * mtau * Cdt + 2 * Cdt^2 ).
Proof.
  intros sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt Hpi Hmu Hh Hdef.
  repeat split.
  - apply v0004_step09_completion_square_first; assumption.
  - apply v0004_step09_completion_square_second; assumption.
  - apply v0004_step09_wick_2d_moments.
Qed.
