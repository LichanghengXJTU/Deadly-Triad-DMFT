From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition v0030_logrho (sig_pi sig_mu tau xi : R) : R :=
  ln (sig_mu / sig_pi) + (1 / 2) * xi ^ 2
  - (sig_mu ^ 2 / (2 * sig_pi ^ 2)) * (xi + tau / sig_mu) ^ 2.

Definition v0030_logrho_sq (sig_pi sig_mu Delta tau xi : R) : R :=
  ln (sig_mu / sig_pi)
  - (Delta / (2 * sig_pi ^ 2)) * (xi + (sig_mu * tau) / Delta) ^ 2
  + tau ^ 2 / (2 * Delta).

Theorem v0030_ngq_step09_compact_measure_pole_elimination :
  forall (sig_pi sig_mu Delta Btau tau xi : R),
    0 < sig_pi ->
    0 < sig_mu ->
    Delta = sig_mu ^ 2 - sig_pi ^ 2 ->
    0 < Delta ->
    Rabs tau <= Btau ->
    and (v0030_logrho sig_pi sig_mu tau xi =
         v0030_logrho_sq sig_pi sig_mu Delta tau xi)
        (and (v0030_logrho sig_pi sig_mu tau xi <=
              ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Delta))
             (and (exp (v0030_logrho sig_pi sig_mu tau xi) <=
                   (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * Delta)))
                  ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
                   - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2))).
Proof.
  intros sig_pi sig_mu Delta Btau tau xi Hpi Hmu HDelta HDelta_pos Habs.
  assert (Hlogid :
    v0030_logrho sig_pi sig_mu tau xi =
    v0030_logrho_sq sig_pi sig_mu Delta tau xi).
  { unfold v0030_logrho, v0030_logrho_sq.
    rewrite HDelta.
    field; repeat split; nra. }
  assert (Hlogbound :
    v0030_logrho sig_pi sig_mu tau xi <=
    ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Delta)).
  { rewrite Hlogid.
    unfold v0030_logrho_sq.
    set (u := xi + (sig_mu * tau) / Delta).
    assert (Hsq : tau ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Habs; destruct (Rcase_abs tau); nra).
    assert (Hk : 0 <= Delta / (2 * sig_pi ^ 2)).
    { apply Rlt_le.
      unfold Rdiv.
      apply Rmult_lt_0_compat.
      - exact HDelta_pos.
      - apply Rinv_0_lt_compat. nra. }
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hku : 0 <= (Delta / (2 * sig_pi ^ 2)) * u ^ 2) by
      (apply Rmult_le_pos; [exact Hk | exact Hu2]).
    assert (Hdiv : tau ^ 2 / (2 * Delta) <= Btau ^ 2 / (2 * Delta)).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - apply Rlt_le. apply Rinv_0_lt_compat. lra.
      - exact Hsq. }
    lra. }
  assert (Hexpbound :
    exp (v0030_logrho sig_pi sig_mu tau xi) <=
    (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * Delta))).
  { assert (Hratio_pos : 0 < sig_mu / sig_pi).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      - exact Hmu.
      - apply Rinv_0_lt_compat. exact Hpi. }
    assert (Hmono :
      exp (v0030_logrho sig_pi sig_mu tau xi) <=
      exp (ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Delta))).
    { destruct (Rlt_le_dec (v0030_logrho sig_pi sig_mu tau xi)
                           (ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Delta)))
        as [Hlt | Hge].
      - apply Rlt_le. apply exp_increasing. exact Hlt.
      - assert (Heq : v0030_logrho sig_pi sig_mu tau xi =
                      ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Delta)) by lra.
        rewrite Heq. apply Rle_refl. }
    assert (Hexp_eq :
      exp (ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Delta)) =
      (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * Delta))).
    { rewrite exp_plus.
      assert (Hexp_ln : exp (ln (sig_mu / sig_pi)) = sig_mu / sig_pi).
      { apply exp_ln. exact Hratio_pos. }
      rewrite Hexp_ln.
      reflexivity. }
    rewrite <- Hexp_eq.
    exact Hmono. }
  repeat split.
  - exact Hlogid.
  - exact Hlogbound.
  - exact Hexpbound.
  - field; repeat split; lra.
Qed.
