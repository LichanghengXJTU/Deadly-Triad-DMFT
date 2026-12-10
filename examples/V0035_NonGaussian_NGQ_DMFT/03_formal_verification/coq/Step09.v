From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Lemma v0035_exp_le_of_le : forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y Hxy.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - left. apply exp_increasing. exact Hlt.
  - assert (Heq : x = y) by lra.
    rewrite Heq.
    right. reflexivity.
Qed.

Theorem v0035_ngq_step09_compact_measure_pole_elimination :
  forall sig_mu sig_pi B_tau tau xi : R,
    sig_mu = 1 ->
    sig_pi = 4 / 5 ->
    0 <= B_tau ->
    Rabs tau <= B_tau ->
    (0 < sig_mu ^ 2 - sig_pi ^ 2) /\
    (ln (sig_mu / sig_pi) + xi ^ 2 / 2 -
       (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
     = ln (sig_mu / sig_pi) -
       ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) +
       tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (exp (ln (sig_mu / sig_pi) + xi ^ 2 / 2 -
       (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
     <= sig_mu / sig_pi *
        exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) /\
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
     - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 +
       (25 / 18) * tau ^ 2).
Proof.
  intros sig_mu sig_pi B_tau tau xi Hsm Hsp HB Habs.
  subst sig_mu.
  subst sig_pi.
  set (delta := 1 ^ 2 - (4 / 5) ^ 2).
  assert (Hdelta : delta = 9 / 25) by (unfold delta; field; nra).
  assert (Hdelta_pos : 0 < delta) by (rewrite Hdelta; lra).
  assert (Hfrac_pos : 0 < 1 / (4 / 5)).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. lra. }
  set (u := xi + 1 * tau / delta).
  set (C := (delta / (2 * (4 / 5) ^ 2)) * u ^ 2).
  set (Tval := tau ^ 2 / (2 * delta)).
  set (BTval := B_tau ^ 2 / (2 * delta)).
  assert (Hmain :
    xi ^ 2 / 2 - (1 * xi + tau) ^ 2 / (2 * (4 / 5) ^ 2)
    = - C + Tval).
  { unfold C, Tval, u. rewrite Hdelta. field; nra. }
  assert (Hlog_eq :
    ln (1 / (4 / 5)) + xi ^ 2 / 2 -
      (1 * xi + tau) ^ 2 / (2 * (4 / 5) ^ 2)
    = ln (1 / (4 / 5)) - C + Tval) by lra.
  assert (Hcoef_nonneg : 0 <= delta / (2 * (4 / 5) ^ 2)).
  { unfold Rdiv. apply Rmult_le_pos.
    - left. exact Hdelta_pos.
    - left. apply Rinv_0_lt_compat. nra. }
  assert (Hu2 : 0 <= u ^ 2) by nra.
  assert (Hterm_nonneg : 0 <= C).
  { unfold C. apply Rmult_le_pos; assumption. }
  assert (Htau_sq : tau ^ 2 <= B_tau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau) as [Hneg | Hnonneg]; nra. }
  assert (Htau_div : Tval <= BTval).
  { unfold Tval, BTval. unfold Rdiv. apply Rmult_le_compat_r.
    - left. apply Rinv_0_lt_compat. nra.
    - exact Htau_sq. }
  assert (Hlog_le :
    ln (1 / (4 / 5)) + xi ^ 2 / 2 -
      (1 * xi + tau) ^ 2 / (2 * (4 / 5) ^ 2)
    <= ln (1 / (4 / 5)) + BTval).
  { rewrite Hlog_eq. lra. }
  assert (Hexp_le :
    exp (ln (1 / (4 / 5)) + xi ^ 2 / 2 -
         (1 * xi + tau) ^ 2 / (2 * (4 / 5) ^ 2))
    <= exp (ln (1 / (4 / 5)) + BTval)).
  { apply v0035_exp_le_of_le. exact Hlog_le. }
  assert (Hfac :
    exp (ln (1 / (4 / 5)) + BTval)
    = (1 / (4 / 5)) * exp BTval).
  { rewrite exp_plus.
    rewrite (exp_ln (1 / (4 / 5)) Hfrac_pos).
    reflexivity. }
  repeat split.
  - exact Hdelta_pos.
  - exact Hlog_eq.
  - eapply Rle_trans.
    + exact Hexp_le.
    + rewrite Hfac. apply Rle_refl.
  - field; nra.
Qed.
