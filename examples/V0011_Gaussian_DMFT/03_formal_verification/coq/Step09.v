From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Lemma v0011_sq_nonzero : forall x : R, x <> 0 -> x ^ 2 <> 0.
Proof.
  intros x Hx Hsq.
  apply Hx.
  replace (x ^ 2) with (x * x) in Hsq by ring.
  apply Rmult_integral in Hsq.
  destruct Hsq as [H | H]; exact H.
Qed.

Theorem v0011_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi h Cdd Cdt Ctt mD mtau : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    0 < h ->
    ((- xi ^ 2 / 2 + (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
       = (- (1 / 2)) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) /\
    (- xi ^ 2 / 2 + 2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
       = (- (h / (2 * sig_pi ^ 2))) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) /\
    ((h - 2 * Ctt > 0) <-> (Ctt < h / 2)) /\
    ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
       = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
         + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2)).
Proof.
  intros sig_pi sig_mu tau xi h Cdd Cdt Ctt mD mtau Hpi Hmu Hhdef Hhpos.
  split.
  { assert (Hpi2 : sig_pi ^ 2 <> 0).
    { apply v0011_sq_nonzero; exact Hpi. }
    assert (Hmu2 : sig_mu ^ 2 <> 0).
    { apply v0011_sq_nonzero; exact Hmu. }
    field; try assumption; nra. }
  split.
  { subst h.
    assert (Hpi2 : sig_pi ^ 2 <> 0).
    { apply v0011_sq_nonzero; exact Hpi. }
    assert (Hden : 2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0) by nra.
    field; try assumption; nra. }
  split.
  { split.
    - intro Hpositive. lra.
    - intro Hless. lra. }
  { ring. }
Qed.
