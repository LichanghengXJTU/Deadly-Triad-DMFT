From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition v0036_logrho (sigma_mu sigma_pi delta xi tau : R) : R :=
  ln (sigma_mu / sigma_pi)
  - ((delta / (2 * sigma_pi ^ 2)) *
       (xi + sigma_mu * tau / delta) ^ 2)
  + tau ^ 2 / (2 * delta).

Theorem v0036_ngq_step09_compact_measure_pole_elimination :
  forall (sigma_mu sigma_pi delta xi tau Btau : R),
    0 < sigma_pi ->
    0 < sigma_mu ->
    sigma_pi < sigma_mu ->
    delta = sigma_mu ^ 2 - sigma_pi ^ 2 ->
    Rabs tau <= Btau ->
    delta > 0 /\
    sigma_pi < sigma_mu /\
    v0036_logrho sigma_mu sigma_pi delta xi tau =
      (ln (sigma_mu / sigma_pi)
       - (tau + sigma_mu * xi) ^ 2 / (2 * sigma_pi ^ 2)
       + xi ^ 2 / 2) /\
    v0036_logrho sigma_mu sigma_pi delta xi tau <=
      ln (sigma_mu / sigma_pi) + Btau ^ 2 / (2 * delta) /\
    exp (v0036_logrho sigma_mu sigma_pi delta xi tau) <=
      (sigma_mu / sigma_pi) * exp (Btau ^ 2 / (2 * delta)) /\
    (ln (5 / 4)
     - ((1 - (4 / 5) ^ 2) / (2 * (4 / 5) ^ 2)) *
         (xi + 1 * tau / (1 - (4 / 5) ^ 2)) ^ 2
     + tau ^ 2 / (2 * (1 - (4 / 5) ^ 2))
     =
     ln (5 / 4)
     - 9 / 32 * (xi + 25 / 9 * tau) ^ 2
     + 25 / 18 * tau ^ 2).
Proof.
  intros sigma_mu sigma_pi delta xi tau Btau Hspi Hmu Hlt Hdelta Habs.
  assert (Hdelta_pos : 0 < delta) by (rewrite Hdelta; nra).
  assert (Habs_sq : tau ^ 2 <= Btau ^ 2) by
    (unfold Rabs in Habs; destruct (Rcase_abs tau); nra).
  assert (Htau_bound : tau ^ 2 / (2 * delta) <= Btau ^ 2 / (2 * delta)).
  { unfold Rdiv. apply Rmult_le_compat_r.
    - apply Rlt_le. apply Rinv_0_lt_compat. lra.
    - exact Habs_sq. }
  assert (Hneg_square :
      - ((delta / (2 * sigma_pi ^ 2)) *
           (xi + sigma_mu * tau / delta) ^ 2) <= 0).
  { assert (HA : 0 <= delta / (2 * sigma_pi ^ 2)).
    { apply Rlt_le. unfold Rdiv. apply Rmult_lt_0_compat.
      - exact Hdelta_pos.
      - apply Rinv_0_lt_compat. nra. }
    assert (HS : 0 <= (xi + sigma_mu * tau / delta) ^ 2).
    { set (u := xi + sigma_mu * tau / delta). nra. }
    assert (HP : 0 <= (delta / (2 * sigma_pi ^ 2)) *
          (xi + sigma_mu * tau / delta) ^ 2)
      by (apply Rmult_le_pos; assumption).
    lra. }
  assert (Hlog_bound :
      v0036_logrho sigma_mu sigma_pi delta xi tau <=
      ln (sigma_mu / sigma_pi) + Btau ^ 2 / (2 * delta)).
  { unfold v0036_logrho. lra. }
  repeat split.
  - exact Hdelta_pos.
  - exact Hlt.
  - unfold v0036_logrho. rewrite Hdelta.
    field; repeat split; try (apply Rgt_not_eq; nra); try nra; try lra.
  - exact Hlog_bound.
  - assert (Hexp_le :
        exp (v0036_logrho sigma_mu sigma_pi delta xi tau) <=
        exp (ln (sigma_mu / sigma_pi) + Btau ^ 2 / (2 * delta))).
    { destruct (Rlt_le_dec (v0036_logrho sigma_mu sigma_pi delta xi tau)
                (ln (sigma_mu / sigma_pi) + Btau ^ 2 / (2 * delta)))
        as [Hltlog | Hge].
      - apply Rlt_le. apply exp_increasing. exact Hltlog.
      - assert (Heq : v0036_logrho sigma_mu sigma_pi delta xi tau =
                      ln (sigma_mu / sigma_pi) + Btau ^ 2 / (2 * delta))
          by lra.
        rewrite Heq. reflexivity. }
    rewrite exp_plus in Hexp_le.
    assert (Hratio : 0 < sigma_mu / sigma_pi) by
      (unfold Rdiv; apply Rmult_lt_0_compat;
       [ exact Hmu | apply Rinv_0_lt_compat; exact Hspi ]).
    rewrite (exp_ln (sigma_mu / sigma_pi) Hratio) in Hexp_le.
    exact Hexp_le.
  - field; repeat split; try (apply Rgt_not_eq; nra); try nra; try lra.
Qed.
