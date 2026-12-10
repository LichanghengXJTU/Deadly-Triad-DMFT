From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Lemma v0023_step09_sq_ne_zero : forall x : R, x <> 0 -> x ^ 2 <> 0.
Proof.
  intros x Hx Hx2.
  apply Hx.
  assert (Hxx : x * x = 0).
  { replace (x * x) with (x ^ 2) by ring. exact Hx2. }
  apply Rmult_integral in Hxx.
  destruct Hxx as [H0 | H0]; exact H0.
Qed.

Lemma v0023_step09_mul_ne_zero : forall x y : R, x <> 0 -> y <> 0 -> x * y <> 0.
Proof.
  intros x y Hx Hy Hxy.
  apply Rmult_integral in Hxy.
  destruct Hxy as [H0 | H0].
  - apply Hx. exact H0.
  - apply Hy. exact H0.
Qed.

Theorem v0023_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    (((- (xi ^ 2) / 2) +
        (((- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))) +
          (xi ^ 2 / 2))))
      = ((- (1 / 2)) *
          (((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2)))
    /\
    (((- (xi ^ 2) / 2) +
        2 * (((- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))) +
              (xi ^ 2 / 2))))
      = (((- ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
           (((xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2))) +
         (tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2))))
    /\
    (forall (mD mtau Cdd Cdt Ctt : R),
      (((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
           4 * mD * mtau * Cdt + 2 * Cdt ^ 2)
        = (mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt +
             Cdd * mtau ^ 2 + Cdd * Ctt +
             4 * mD * mtau * Cdt + 2 * Cdt ^ 2))).
Proof.
  intros sig_pi sig_mu tau xi Hpi Hmu Hhne.
  repeat split.
  - assert (Hpi2 : sig_pi ^ 2 <> 0).
    { apply v0023_step09_sq_ne_zero. exact Hpi. }
    assert (Hmu2 : sig_mu ^ 2 <> 0).
    { apply v0023_step09_sq_ne_zero. exact Hmu. }
    assert (Hden_pi : 2 * sig_pi ^ 2 <> 0).
    { apply v0023_step09_mul_ne_zero.
      - lra.
      - exact Hpi2. }
    assert (Hden_mu : 2 * sig_mu ^ 2 <> 0).
    { apply v0023_step09_mul_ne_zero.
      - lra.
      - exact Hmu2. }
    assert (Hmupi : sig_mu * sig_pi <> 0).
    { apply v0023_step09_mul_ne_zero; assumption. }
    assert (Hpimu : sig_pi * sig_mu <> 0).
    { apply v0023_step09_mul_ne_zero; assumption. }
    field; try assumption; try lra; try nra;
      try (apply v0023_step09_mul_ne_zero; assumption).
  - assert (Hpi2 : sig_pi ^ 2 <> 0).
    { apply v0023_step09_sq_ne_zero. exact Hpi. }
    assert (Hden_pi : 2 * sig_pi ^ 2 <> 0).
    { apply v0023_step09_mul_ne_zero.
      - lra.
      - exact Hpi2. }
    assert (Hh2 : (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2 <> 0).
    { apply v0023_step09_sq_ne_zero. exact Hhne. }
    assert (Hden_h : 2 * (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0).
    { apply v0023_step09_mul_ne_zero.
      - lra.
      - exact Hhne. }
    field; try assumption; try lra; try nra;
      try (apply v0023_step09_mul_ne_zero; assumption).
  - intros mD mtau Cdd Cdt Ctt.
    ring.
Qed.
