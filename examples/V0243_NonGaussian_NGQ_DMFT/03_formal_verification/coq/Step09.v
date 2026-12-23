From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_exp_arg (sigmu sigpi tau xi : R) : R :=
  - (((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2)) + xi ^ 2 / 2.

Definition step09_completed_arg (sigmu sigpi tau xi : R) : R :=
  - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
       (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2)
  + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)).

Definition step09_rho (sigmu sigpi tau xi : R) : R :=
  (sigmu / sigpi) * exp (step09_exp_arg sigmu sigpi tau xi).

Definition step09_log_rho_completed (sigmu sigpi tau xi : R) : R :=
  ln (sigmu / sigpi) + step09_completed_arg sigmu sigpi tau xi.

Definition step09_canon_exp_arg (tau xi : R) : R :=
  (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2.

Definition step09_canon_completed_arg (tau xi : R) : R :=
  - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) + (25 / 18) * tau ^ 2.

Definition step09_canon_rho (tau xi : R) : R :=
  (5 / 4) * exp (step09_canon_exp_arg tau xi).

Definition step09_canon_log_rho_completed (tau xi : R) : R :=
  ln (5 / 4) + step09_canon_completed_arg tau xi.

Lemma step09_exp_le : forall x y : R, x <= y -> exp x <= exp y.
Proof.
  intros x y Hxy.
  destruct (Rlt_le_dec x y) as [Hlt | Hge].
  - left. apply exp_increasing. exact Hlt.
  - assert (Heq : x = y) by lra.
    subst y. right. reflexivity.
Qed.

Lemma step09_exp_arg_eq_completed :
  forall sigmu sigpi tau xi : R,
    0 < sigpi -> sigpi < sigmu ->
    step09_exp_arg sigmu sigpi tau xi =
    step09_completed_arg sigmu sigpi tau xi.
Proof.
  intros sigmu sigpi tau xi Hspi Hsm.
  assert (Hkpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
  assert (Hk : sigmu ^ 2 - sigpi ^ 2 <> 0) by lra.
  unfold step09_exp_arg, step09_completed_arg.
  field; repeat split; try assumption; try lra; try nra.
Qed.

Lemma step09_completed_arg_le :
  forall sigmu sigpi Btau tau xi : R,
    0 < sigpi -> sigpi < sigmu -> Rabs tau <= Btau ->
    step09_completed_arg sigmu sigpi tau xi <=
    Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)).
Proof.
  intros sigmu sigpi Btau tau xi Hspi Hsm Habs.
  assert (Hk : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
  unfold step09_completed_arg.
  set (u := xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau).
  assert (Hu2 : 0 <= u ^ 2) by nra.
  assert (Hden : 0 < 2 * sigpi ^ 2) by nra.
  assert (Hcoef : 0 <= (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
  { unfold Rdiv. left. apply Rmult_lt_0_compat.
    - exact Hk.
    - apply Rinv_0_lt_compat. exact Hden. }
  assert (Hprod : 0 <= ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2).
  { apply Rmult_le_pos; assumption. }
  assert (Htau_sq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau); nra. }
  assert (Hdiv : tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
                 Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
  { unfold Rdiv. apply Rmult_le_compat_r.
    - left. apply Rinv_0_lt_compat. lra.
    - exact Htau_sq. }
  lra.
Qed.

Lemma step09_log_rho_eq_completed :
  forall sigmu sigpi tau xi : R,
    0 < sigpi -> sigpi < sigmu ->
    ln (step09_rho sigmu sigpi tau xi) =
    step09_log_rho_completed sigmu sigpi tau xi.
Proof.
  intros sigmu sigpi tau xi Hspi Hsm.
  unfold step09_rho, step09_log_rho_completed.
  assert (Hrpos : 0 < sigmu / sigpi).
  { apply Rdiv_lt_0_compat; lra. }
  assert (Hepos : 0 < exp (step09_exp_arg sigmu sigpi tau xi)).
  { apply exp_pos. }
  rewrite (ln_mult (sigmu / sigpi)
                   (exp (step09_exp_arg sigmu sigpi tau xi)) Hrpos Hepos).
  rewrite ln_exp.
  rewrite (step09_exp_arg_eq_completed sigmu sigpi tau xi Hspi Hsm).
  reflexivity.
Qed.

Lemma step09_rho_le :
  forall sigmu sigpi Btau tau xi : R,
    0 < sigpi -> sigpi < sigmu -> Rabs tau <= Btau ->
    step09_rho sigmu sigpi tau xi <=
    (sigmu / sigpi) * exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
Proof.
  intros sigmu sigpi Btau tau xi Hspi Hsm Habs.
  unfold step09_rho.
  assert (Harg : step09_exp_arg sigmu sigpi tau xi <=
                 Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
  { rewrite (step09_exp_arg_eq_completed sigmu sigpi tau xi Hspi Hsm).
    exact (step09_completed_arg_le sigmu sigpi Btau tau xi Hspi Hsm Habs). }
  assert (Hexp : exp (step09_exp_arg sigmu sigpi tau xi) <=
                 exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
  { apply step09_exp_le. exact Harg. }
  assert (Hratio : 0 <= sigmu / sigpi).
  { left. apply Rdiv_lt_0_compat; lra. }
  apply Rmult_le_compat_l; [exact Hratio | exact Hexp].
Qed.

Lemma step09_canon_exp_arg_eq_completed :
  forall tau xi : R,
    step09_canon_exp_arg tau xi = step09_canon_completed_arg tau xi.
Proof.
  intros tau xi.
  unfold step09_canon_exp_arg, step09_canon_completed_arg.
  field; repeat split; try lra; try nra.
Qed.

Lemma step09_canon_completed_arg_le :
  forall Btau tau xi : R,
    Rabs tau <= Btau ->
    step09_canon_completed_arg tau xi <= (25 / 18) * Btau ^ 2.
Proof.
  intros Btau tau xi Habs.
  unfold step09_canon_completed_arg.
  set (v := xi + (25 / 9) * tau).
  assert (Hv2 : 0 <= v ^ 2) by nra.
  assert (Hcoef : 0 <= 9 / 32).
  { left. apply Rdiv_lt_0_compat; lra. }
  assert (Hprod : 0 <= (9 / 32) * v ^ 2).
  { apply Rmult_le_pos; assumption. }
  assert (Htau_sq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau); nra. }
  assert (Hscale : (25 / 18) * tau ^ 2 <= (25 / 18) * Btau ^ 2).
  { apply Rmult_le_compat_l.
    - left. apply Rdiv_lt_0_compat; lra.
    - exact Htau_sq. }
  lra.
Qed.

Lemma step09_canon_log_rho_eq_completed :
  forall tau xi : R,
    ln (step09_canon_rho tau xi) = step09_canon_log_rho_completed tau xi.
Proof.
  intros tau xi.
  unfold step09_canon_rho, step09_canon_log_rho_completed.
  assert (Hcpos : 0 < 5 / 4).
  { apply Rdiv_lt_0_compat; lra. }
  assert (Hepos : 0 < exp (step09_canon_exp_arg tau xi)).
  { apply exp_pos. }
  rewrite (ln_mult (5 / 4) (exp (step09_canon_exp_arg tau xi)) Hcpos Hepos).
  rewrite ln_exp.
  rewrite (step09_canon_exp_arg_eq_completed tau xi).
  reflexivity.
Qed.

Lemma step09_canon_rho_le :
  forall Btau tau xi : R,
    Rabs tau <= Btau ->
    step09_canon_rho tau xi <= (5 / 4) * exp ((25 / 18) * Btau ^ 2).
Proof.
  intros Btau tau xi Habs.
  unfold step09_canon_rho.
  assert (Harg : step09_canon_exp_arg tau xi <= (25 / 18) * Btau ^ 2).
  { rewrite (step09_canon_exp_arg_eq_completed tau xi).
    exact (step09_canon_completed_arg_le Btau tau xi Habs). }
  assert (Hexp : exp (step09_canon_exp_arg tau xi) <=
                 exp ((25 / 18) * Btau ^ 2)).
  { apply step09_exp_le. exact Harg. }
  assert (Hc : 0 <= 5 / 4).
  { left. apply Rdiv_lt_0_compat; lra. }
  apply Rmult_le_compat_l; [exact Hc | exact Hexp].
Qed.

Theorem v0243_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R)
         (tau_vec xi_vec : nat -> R)
         (sigmu sigpi Btau : R),
    0 < sigpi ->
    sigpi < sigmu ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau_vec q) <= Btau) ->
    (forall tau xi,
       ln (step09_rho sigmu sigpi tau xi) =
       step09_log_rho_completed sigmu sigpi tau xi) /\
    (forall tau xi,
       Rabs tau <= Btau ->
       ln (step09_rho sigmu sigpi tau xi) <=
       ln (sigmu / sigpi) + Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) /\
    (forall tau xi,
       0 < step09_rho sigmu sigpi tau xi) /\
    (forall tau xi,
       Rabs tau <= Btau ->
       step09_rho sigmu sigpi tau xi <=
       (sigmu / sigpi) * exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) /\
    (sumN Q (fun q => wq q * step09_rho sigmu sigpi (tau_vec q) (xi_vec q)) <=
       (sigmu / sigpi) * exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) /\
    (forall tau xi,
       ln (step09_canon_rho tau xi) = step09_canon_log_rho_completed tau xi) /\
    (forall tau xi,
       Rabs tau <= Btau ->
       step09_canon_rho tau xi <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
Proof.
  intros Q wq tau_vec xi_vec sigmu sigpi Btau Hspi Hsm Hw Hwq Htau.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - intros tau xi. apply step09_log_rho_eq_completed; assumption.
  - intros tau xi Habs.
    rewrite (step09_log_rho_eq_completed sigmu sigpi tau xi Hspi Hsm).
    unfold step09_log_rho_completed.
    assert (Hle := step09_completed_arg_le sigmu sigpi Btau tau xi Hspi Hsm Habs).
    lra.
  - intros tau xi.
    unfold step09_rho.
    apply Rmult_lt_0_compat.
    + apply Rdiv_lt_0_compat; lra.
    + apply exp_pos.
  - intros tau xi Habs.
    exact (step09_rho_le sigmu sigpi Btau tau xi Hspi Hsm Habs).
  - set (M := (sigmu / sigpi) * exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
    assert (Hdiff : 0 <= sumN Q
      (fun q => wq q * M - wq q * step09_rho sigmu sigpi (tau_vec q) (xi_vec q))).
    { apply sumN_nonneg_base. intros q Hq.
      assert (Hrq : step09_rho sigmu sigpi (tau_vec q) (xi_vec q) <= M).
      { exact (step09_rho_le sigmu sigpi Btau (tau_vec q) (xi_vec q)
                 Hspi Hsm (Htau q Hq)). }
      replace (wq q * M - wq q * step09_rho sigmu sigpi (tau_vec q) (xi_vec q))
        with (wq q * (M - step09_rho sigmu sigpi (tau_vec q) (xi_vec q))) by ring.
      apply Rmult_le_pos.
      + exact (Hwq q Hq).
      + lra. }
    rewrite (sumN_minus Q (fun q => wq q * M)
               (fun q => wq q * step09_rho sigmu sigpi (tau_vec q) (xi_vec q))) in Hdiff.
    rewrite (sumN_scale_r Q M wq) in Hdiff.
    rewrite Hw in Hdiff.
    lra.
  - intros tau xi. apply step09_canon_log_rho_eq_completed.
  - intros tau xi Habs.
    exact (step09_canon_rho_le Btau tau xi Habs).
Qed.
