From Coq Require Import Reals Lra Psatz.

Open Scope R_scope.

Theorem v0033_ngq_step09_compact_measure_pole_elimination :
  forall (sig_mu sig_pi tau xi B_tau : R),
    sig_mu > 0 ->
    sig_pi > 0 ->
    sig_mu ^ 2 - sig_pi ^ 2 > 0 ->
    Rabs tau <= B_tau ->
    and
      (ln (sig_mu / sig_pi) -
         ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
         tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) =
       ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2 -
         (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
      (and
        (ln (sig_mu / sig_pi) +
           tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) <=
         ln (sig_mu / sig_pi) +
           B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
        ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
         -(9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2)).
Proof.
  intros sig_mu sig_pi tau xi B_tau Hmu Hpi HD Habs.
  repeat split.
  - field; repeat split; try lra; try nra.
  - assert (HB : 0 <= B_tau).
    { apply Rle_trans with (Rabs tau); [apply Rabs_pos | exact Habs]. }
    assert (Hsq : tau ^ 2 <= B_tau ^ 2).
    { unfold Rabs in Habs.
      destruct (Rcase_abs tau) as [Hlt | Hge]; nra. }
    apply Rplus_le_compat_l.
    unfold Rdiv.
    apply Rmult_le_compat_r.
    + left. apply Rinv_0_lt_compat. nra.
    + exact Hsq.
  - field; repeat split; try lra; try nra.
Qed.
