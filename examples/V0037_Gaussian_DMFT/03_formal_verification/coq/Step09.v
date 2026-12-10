From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Lemma v0037_sq_nonzero : forall x : R, x <> 0 -> x ^ 2 <> 0.
Proof.
  intros x Hx Hsq.
  apply Hx.
  replace (x ^ 2) with (x * x) in Hsq by ring.
  apply Rmult_integral in Hsq.
  destruct Hsq as [H0 | H0]; exact H0.
Qed.

Theorem v0037_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    0 < h ->
    h <> 0 ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    (((- (xi ^ 2)) / 2) +
      ((- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))) + (xi ^ 2) / 2)
      = (- (1 / 2)) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2)
    /\
    (((- (xi ^ 2)) / 2) +
      2 * ((- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))) + (xi ^ 2) / 2)
      = (- (h / (2 * sig_pi ^ 2))) *
          (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h)
    /\
    ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
      4 * mD * mtau * Cdt + 2 * Cdt ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt +
        Cdd * mtau ^ 2 + Cdd * Ctt +
        4 * mD * mtau * Cdt + 2 * Cdt * Cdt).
Proof.
  intros sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt Hpi Hmu Hhpos Hhnz Hhrel.
  repeat split.
  - assert (Hpi2 : sig_pi ^ 2 <> 0) by (apply v0037_sq_nonzero; exact Hpi).
    assert (Hmu2 : sig_mu ^ 2 <> 0) by (apply v0037_sq_nonzero; exact Hmu).
    field; repeat split; try assumption; try lra; try nra; try ring.
  - subst h.
    assert (Hpi2 : sig_pi ^ 2 <> 0) by (apply v0037_sq_nonzero; exact Hpi).
    assert (Hmu2 : sig_mu ^ 2 <> 0) by (apply v0037_sq_nonzero; exact Hmu).
    field; repeat split; try assumption; try lra; try nra; try ring.
  - ring.
Qed.
