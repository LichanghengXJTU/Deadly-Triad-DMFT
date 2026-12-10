From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Lemma exp_le_v0032 : forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y H.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - apply Rlt_le. apply exp_increasing. exact Hlt.
  - assert (Heq : x = y) by lra.
    subst. apply Rle_refl.
Qed.

Lemma sq_nonneg_v0032 : forall x : R, 0 <= x ^ 2.
Proof.
  intro x. nra.
Qed.

Lemma ngq_step09_complete_square :
  forall sig_mu sig_pi tau xi D : R,
    sig_pi <> 0 ->
    D <> 0 ->
    D = sig_mu ^ 2 - sig_pi ^ 2 ->
    xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) =
    tau ^ 2 / (2 * D) -
    D / (2 * sig_pi ^ 2) * (xi + sig_mu * tau / D) ^ 2.
Proof.
  intros sig_mu sig_pi tau xi D Hpi HD HD_eq.
  subst D.
  field; nra.
Qed.

Theorem v0032_ngq_step09_compact_measure_pole_elimination :
  forall sig_mu sig_pi B_tau tau xi : R,
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= B_tau ->
    Rabs tau <= B_tau ->
    let D := sig_mu ^ 2 - sig_pi ^ 2 in
    let rho := exp (ln (sig_mu / sig_pi) + xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)) in
    (ln rho = ln (sig_mu / sig_pi) + xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)) /\
    (ln rho = ln (sig_mu / sig_pi) + tau ^ 2 / (2 * D) - D / (2 * sig_pi ^ 2) * (xi + sig_mu * tau / D) ^ 2) /\
    (ln rho <= ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * D)) /\
    (0 < rho /\ rho <= (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * D))).
Proof.
  intros sig_mu sig_pi B_tau tau xi Hpi Hmu HB Htau.
  simpl.
  set (D := sig_mu ^ 2 - sig_pi ^ 2).
  set (rho := exp (ln (sig_mu / sig_pi) + xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))).
  assert (HDpos : 0 < D) by (unfold D; nra).
  assert (HDnz : D <> 0) by lra.
  assert (Hpi_nz : sig_pi <> 0) by lra.
  assert (Hmu_pos : 0 < sig_mu) by lra.
  assert (Hratio_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - exact Hmu_pos.
    - apply Rinv_0_lt_compat. exact Hpi. }
  assert (HD_eq : D = sig_mu ^ 2 - sig_pi ^ 2) by reflexivity.
  assert (Hlog_orig : ln rho = ln (sig_mu / sig_pi) + xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)).
  { unfold rho. rewrite ln_exp. reflexivity. }
  assert (Hlog_comp : ln rho = ln (sig_mu / sig_pi) + tau ^ 2 / (2 * D) - D / (2 * sig_pi ^ 2) * (xi + sig_mu * tau / D) ^ 2).
  { unfold rho. rewrite ln_exp.
    assert (Halg := ngq_step09_complete_square sig_mu sig_pi tau xi D Hpi_nz HDnz HD_eq).
    replace (ln (sig_mu / sig_pi) + xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
      with (ln (sig_mu / sig_pi) + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))) by lra.
    rewrite Halg.
    lra. }
  assert (Hsq : tau ^ 2 <= B_tau ^ 2).
  { unfold Rabs in Htau. destruct (Rcase_abs tau); nra. }
  assert (Hcoef_pos : 0 < D / (2 * sig_pi ^ 2)).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - exact HDpos.
    - apply Rinv_0_lt_compat. nra. }
  assert (Hnonneg : 0 <= D / (2 * sig_pi ^ 2) * (xi + sig_mu * tau / D) ^ 2).
  { apply Rmult_le_pos.
    - apply Rlt_le. exact Hcoef_pos.
    - apply sq_nonneg_v0032. }
  assert (Hstep1 : ln rho <= ln (sig_mu / sig_pi) + tau ^ 2 / (2 * D)).
  { rewrite Hlog_comp. lra. }
  assert (Hstep2 : ln (sig_mu / sig_pi) + tau ^ 2 / (2 * D) <= ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * D)).
  { assert (Hinv_pos : 0 < / (2 * D)) by (apply Rinv_0_lt_compat; nra).
    assert (Hdiv : tau ^ 2 / (2 * D) <= B_tau ^ 2 / (2 * D)).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - apply Rlt_le. exact Hinv_pos.
      - exact Hsq. }
    lra. }
  assert (Hineq : ln rho <= ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * D)) by lra.
  assert (Hrho_pos : 0 < rho).
  { unfold rho. apply exp_pos. }
  assert (HL_le : ln (sig_mu / sig_pi) + xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) <= ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * D)).
  { rewrite <- Hlog_orig. exact Hineq. }
  assert (Hrho_le_exp : rho <= exp (ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * D))).
  { unfold rho. apply exp_le_v0032. exact HL_le. }
  assert (Hexp_split : exp (ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * D)) = (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * D))).
  { rewrite exp_plus. rewrite exp_ln by (exact Hratio_pos). reflexivity. }
  assert (Hrho_upper : rho <= (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * D))).
  { rewrite <- Hexp_split. exact Hrho_le_exp. }
  split.
  - exact Hlog_orig.
  - split.
    + exact Hlog_comp.
    + split.
      * exact Hineq.
      * split.
        -- exact Hrho_pos.
        -- exact Hrho_upper.
Qed.
