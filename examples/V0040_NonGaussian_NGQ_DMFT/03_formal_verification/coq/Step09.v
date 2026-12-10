From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0040_ngq_step09_compact_measure_pole_elimination :
  forall sigmu sigpi xi tau Btau : R,
    0 < sigpi ->
    sigpi < sigmu ->
    0 <= Btau ->
    Rabs tau <= Btau ->
    (0 < sigmu ^ 2 - sigpi ^ 2) /\
    (ln (sigmu / sigpi) + (1 / 2) * xi ^ 2 -
       (sigmu * xi + tau) ^ 2 / (2 * sigpi ^ 2) =
     ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) -
       ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
         (xi + sigmu * tau / (sigmu ^ 2 - sigpi ^ 2)) ^ 2) /\
    (ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
     ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) /\
    (exp (ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) <=
     exp (ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) /\
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
     - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2).
Proof.
  intros sigmu sigpi xi tau Btau Hsigpi_pos Hsigpi_lt_sigmu HBtau_nonneg Habs.
  assert (HDelta_pos : 0 < sigmu ^ 2 - sigpi ^ 2).
  { replace (sigmu ^ 2 - sigpi ^ 2)
      with ((sigmu - sigpi) * (sigmu + sigpi)) by ring.
    apply Rmult_lt_0_compat; lra. }
  assert (Hsq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs.
    destruct (Rcase_abs tau) as [Hneg | Hnonneg];
      simpl in Habs; nra. }
  assert (Hdiv_le :
    tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
    Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
  { unfold Rdiv.
    apply Rmult_le_compat_r.
    - left. apply Rinv_0_lt_compat. nra.
    - exact Hsq. }
  assert (Hlog_le :
    ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
    ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
    by lra.
  repeat split.
  - exact HDelta_pos.
  - set (L := ln (sigmu / sigpi)).
    field; repeat split; try lra; try nra.
  - exact Hlog_le.
  - destruct (Rlt_le_dec
      (ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
      (ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))))
      as [Hlt | Hge].
    + left. apply exp_increasing. exact Hlt.
    + right. assert (Heq :
        ln (sigmu / sigpi) + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) =
        ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
        by lra.
      rewrite Heq. reflexivity.
  - field; repeat split; try lra; try nra.
Qed.
