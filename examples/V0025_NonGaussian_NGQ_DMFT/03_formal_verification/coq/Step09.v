From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0025_ngq_step09_compact_measure_pole_elimination :
  forall (sig_mu sig_pi tau xi Btau rho : R),
    0 < sig_mu ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    Rabs tau <= Btau ->
    rho = exp (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
               - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)) ->
    (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
       - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
       = ln (sig_mu / sig_pi)
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
         - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
           (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2)
    /\
    (ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
       - (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
       = (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
           (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
         + (Btau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\
    (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
       - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
       <= ln (sig_mu / sig_pi)
          + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\
    (rho <= (sig_mu / sig_pi) *
              exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
Proof.
  intros sig_mu sig_pi tau xi Btau rho Hmu Hpi Hsp Habs Hrho.
  assert (Hle_from_gap : forall A L : R, 0 <= A - L -> L <= A).
  { intros A L Hgap. lra. }
  assert (Hadd_nonneg : forall x y : R, 0 <= x -> 0 <= y -> 0 <= x + y).
  { intros x y Hx Hy. lra. }
  assert (Hle_trans_aux : forall x y z : R, x <= y -> y <= z -> x <= z).
  { intros x y z Hxy Hyz. lra. }
  assert (HD : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Hpi2 : 0 < sig_pi ^ 2) by nra.
  assert (Hsq_tau : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau); nra. }
  assert (Hid1 :
    ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
      - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
    = ln (sig_mu / sig_pi)
      + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
      - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
        (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2).
  { field; repeat split; try lra; try nra. }
  assert (Hid2 :
    ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
      - (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
         - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
    = (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
        (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
      + (Btau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { field; repeat split; try lra; try nra. }
  assert (Hfac1 : 0 <= (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
  { unfold Rdiv. apply Rmult_le_pos.
    - lra.
    - left. apply Rinv_0_lt_compat. nra. }
  assert (Hsq1 :
    0 <= (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2).
  { assert (Hsq_aux : forall u : R, 0 <= u ^ 2) by (intro u; nra).
    exact (Hsq_aux (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2))). }
  assert (Hnonneg1 :
    0 <= (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
        (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2).
  { apply Rmult_le_pos.
    - exact Hfac1.
    - exact Hsq1. }
  assert (Hfac2 :
    0 <= (Btau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { unfold Rdiv. apply Rmult_le_pos.
    - lra.
    - left. apply Rinv_0_lt_compat. nra. }
  assert (Hnonneg_gap :
    0 <= (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
           (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
         + (Btau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { apply Hadd_nonneg.
    - exact Hnonneg1.
    - exact Hfac2. }
  assert (Hineq_log :
    ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
      - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
    <= ln (sig_mu / sig_pi)
       + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { assert (Hgap :
      0 <= (ln (sig_mu / sig_pi)
              + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
           - (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
              - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))).
    { rewrite Hid2. exact Hnonneg_gap. }
    apply Hle_from_gap.
    exact Hgap. }
  repeat split.
  - exact Hid1.
  - exact Hid2.
  - exact Hineq_log.
  - rewrite Hrho.
    assert (Hratio_pos : 0 < sig_mu / sig_pi).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      - exact Hmu.
      - apply Rinv_0_lt_compat. exact Hpi. }
    assert (Hstep1 :
      exp (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
           - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
      <= exp (ln (sig_mu / sig_pi)
              + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    { destruct (Rlt_le_dec
         (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
         (ln (sig_mu / sig_pi)
          + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq :
          ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
            - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
          = ln (sig_mu / sig_pi)
            + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
        { apply Rle_antisym.
          - exact Hineq_log.
          - exact Hge. }
        rewrite Heq. right. reflexivity. }
    assert (Hstep2 :
      exp (ln (sig_mu / sig_pi)
           + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
      <= (sig_mu / sig_pi) *
           exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    { rewrite (exp_plus (ln (sig_mu / sig_pi))
                        (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
      rewrite (exp_ln (sig_mu / sig_pi) Hratio_pos).
      reflexivity. }
    exact (Hle_trans_aux
      (exp (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
            - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)))
      (exp (ln (sig_mu / sig_pi)
            + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
      ((sig_mu / sig_pi) *
         exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
      Hstep1 Hstep2).
Qed.
