From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0034_ngq_step09_compact_measure_pole_elimination :
  forall (sig_mu sig_pi tau xi B_tau rho : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= B_tau ->
    Rabs tau <= B_tau ->
    rho = exp (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
               - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) ->
    and
      (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
         - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
       = ln (sig_mu / sig_pi)
         - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
           * (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
      (and
        (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
           - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
         <= ln (sig_mu / sig_pi)
            + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
        (rho <= exp (ln (sig_mu / sig_pi)
                     + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))).
Proof.
  intros sig_mu sig_pi tau xi B_tau rho Hpi_pos Hmu_gt_pi HB_nonneg Htau_bound Hrho.
  assert (Hsig_mu_pos : 0 < sig_mu) by lra.
  assert (Hd_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Hd_ne : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by lra.
  assert (Halg :
    ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
      - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
    = ln (sig_mu / sig_pi)
      - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
        * (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
      + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { field; nra. }
  assert (Htau_sq : tau ^ 2 <= B_tau ^ 2).
  { unfold Rabs in Htau_bound. destruct (Rcase_abs tau); nra. }
  assert (Hlog_bound :
    ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
      - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
    <= ln (sig_mu / sig_pi)
       + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  {
    rewrite Halg.
    set (D := sig_mu ^ 2 - sig_pi ^ 2).
    set (u := xi + (sig_mu * tau) / D).
    assert (HDpos : 0 < D) by (unfold D; nra).
    assert (Hu2_nonneg : 0 <= u ^ 2) by nra.
    assert (HX_nonneg : 0 <= (D / (2 * sig_pi ^ 2)) * u ^ 2).
    { apply Rmult_le_pos.
      - left. unfold Rdiv. apply Rmult_lt_0_compat.
        + exact HDpos.
        + apply Rinv_0_lt_compat. nra.
      - exact Hu2_nonneg. }
    assert (HX_nonpos : - ((D / (2 * sig_pi ^ 2)) * u ^ 2) <= 0).
    { replace 0 with (-0) by ring.
      apply Ropp_le_contravar.
      exact HX_nonneg. }
    assert (Htau_div : tau ^ 2 / (2 * D) <= B_tau ^ 2 / (2 * D)).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. nra.
      - exact Htau_sq. }
    assert (H1 :
      ln (sig_mu / sig_pi) + (- ((D / (2 * sig_pi ^ 2)) * u ^ 2))
      <= ln (sig_mu / sig_pi) + 0).
    { apply Rplus_le_compat_l. exact HX_nonpos. }
    assert (H2 :
      (ln (sig_mu / sig_pi) + (- ((D / (2 * sig_pi ^ 2)) * u ^ 2)))
        + tau ^ 2 / (2 * D)
      <= (ln (sig_mu / sig_pi) + 0) + B_tau ^ 2 / (2 * D)).
    { apply Rplus_le_compat; [exact H1 | exact Htau_div]. }
    rewrite Rplus_0_r in H2.
    exact H2.
  }
  split.
  { exact Halg. }
  split.
  { exact Hlog_bound. }
  {
    rewrite Hrho.
    destruct (Rlt_le_dec
      (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
         - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))
      (ln (sig_mu / sig_pi)
         + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) as [Hlt | Hge].
    - apply Rlt_le. apply exp_increasing. exact Hlt.
    - assert (Heq :
        (ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
           - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))
        = (ln (sig_mu / sig_pi)
           + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
      { apply Rle_antisym; [exact Hlog_bound | exact Hge]. }
      rewrite Heq.
      apply Rle_refl.
  }
Qed.
