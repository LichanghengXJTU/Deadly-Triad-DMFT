From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_log_expr (sig_mu sig_pi tau xi : R) : R :=
  - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2.

Definition step09_logrho (sig_mu sig_pi tau xi : R) : R :=
  ln (sig_mu / sig_pi) + step09_log_expr sig_mu sig_pi tau xi.

Definition step09_rho (sig_mu sig_pi tau xi : R) : R :=
  exp (step09_logrho sig_mu sig_pi tau xi).

Theorem v0197_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_q : nat -> R)
         (tau xi sig_mu sig_pi delta B_tau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_q q) <= B_tau) ->
    sig_pi = 4 / 5 ->
    sig_mu = 1 ->
    delta = sig_mu ^ 2 - sig_pi ^ 2 ->
    0 < delta ->
    0 < sig_pi ->
    0 < sig_mu ->
    Rabs tau <= B_tau ->
    (ln (step09_rho sig_mu sig_pi tau xi) =
       ln (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
    /\ (step09_log_expr sig_mu sig_pi tau xi =
       - (delta / (2 * sig_pi ^ 2)) * (xi + (sig_mu / delta) * tau) ^ 2
       + tau ^ 2 / (2 * delta))
    /\ (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 =
       - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2)
    /\ (step09_log_expr sig_mu sig_pi tau xi <= B_tau ^ 2 / (2 * delta))
    /\ (step09_rho sig_mu sig_pi tau xi <=
       (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * delta)))
    /\ (sumN Q (fun q : nat => wq q * step09_rho sig_mu sig_pi (tau_q q) xi) <=
       (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * delta))).
Proof.
  intros Q wq tau_q tau xi sig_mu sig_pi delta B_tau
         Hw Hwq Htauq Hpi Hmu Hdelta Hdpos Hpipos Hmupos Htauabs.
  assert (Hpi_ne : sig_pi <> 0) by lra.
  assert (Hdelta_expr_ne : sig_mu ^ 2 - sig_pi ^ 2 <> 0).
  { rewrite <- Hdelta. lra. }
  assert (Hcomp_all : forall s : R,
    step09_log_expr sig_mu sig_pi s xi =
      - (delta / (2 * sig_pi ^ 2)) * (xi + (sig_mu / delta) * s) ^ 2
      + s ^ 2 / (2 * delta)).
  { intro s. unfold step09_log_expr. rewrite Hdelta.
    field; repeat split; try assumption; try lra; try nra. }
  assert (Hcan :
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 =
    - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2).
  { field; repeat split; try lra; try nra. }
  assert (Hlog_all : forall s : R, Rabs s <= B_tau ->
    step09_log_expr sig_mu sig_pi s xi <= B_tau ^ 2 / (2 * delta)).
  { intros s Hs.
    assert (Hs_sq : s ^ 2 <= B_tau ^ 2).
    { unfold Rabs in Hs. destruct (Rcase_abs s); nra. }
    rewrite (Hcomp_all s).
    set (u := xi + (sig_mu / delta) * s).
    set (a := delta / (2 * sig_pi ^ 2)).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Ha : 0 <= a).
    { unfold a, Rdiv. apply Rmult_le_pos.
      - lra.
      - left. apply Rinv_0_lt_compat. nra. }
    assert (Hau : 0 <= a * u ^ 2).
    { apply Rmult_le_pos; assumption. }
    assert (Hneg : (- a) * u ^ 2 <= 0).
    { replace ((- a) * u ^ 2) with (- (a * u ^ 2)) by ring. lra. }
    assert (Hdiv : s ^ 2 / (2 * delta) <= B_tau ^ 2 / (2 * delta)).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. lra.
      - exact Hs_sq. }
    lra. }
  assert (Hratio_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - exact Hmupos.
    - apply Rinv_0_lt_compat. exact Hpipos. }
  assert (Hrho_all : forall s : R, Rabs s <= B_tau ->
    step09_rho sig_mu sig_pi s xi <=
      (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * delta))).
  { intros s Hs.
    assert (Hlog := Hlog_all s Hs).
    assert (Hexple :
      exp (step09_log_expr sig_mu sig_pi s xi) <=
      exp (B_tau ^ 2 / (2 * delta))).
    { destruct (Rlt_le_dec (step09_log_expr sig_mu sig_pi s xi)
                           (B_tau ^ 2 / (2 * delta))) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq : step09_log_expr sig_mu sig_pi s xi =
                      B_tau ^ 2 / (2 * delta)) by lra.
        rewrite Heq. right. reflexivity. }
    unfold step09_rho, step09_logrho.
    rewrite exp_plus.
    rewrite (exp_ln (sig_mu / sig_pi) Hratio_pos).
    apply Rmult_le_compat_l.
    - lra.
    - exact Hexple. }
  assert (Hweighted :
    sumN Q (fun q : nat => wq q * step09_rho sig_mu sig_pi (tau_q q) xi) <=
      (sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * delta))).
  { assert (Hdiff :
      0 <= sumN Q (fun q : nat =>
             wq q * ((sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * delta)))
             - wq q * step09_rho sig_mu sig_pi (tau_q q) xi)).
    { apply sumN_nonneg_base. intros q Hq.
      assert (Hterm :
        wq q * step09_rho sig_mu sig_pi (tau_q q) xi <=
        wq q * ((sig_mu / sig_pi) * exp (B_tau ^ 2 / (2 * delta)))).
      { apply Rmult_le_compat_l.
        - exact (Hwq q Hq).
        - apply Hrho_all. apply Htauq. exact Hq. }
      lra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw in Hdiff.
    lra. }
  repeat match goal with |- _ /\ _ => split end.
  - unfold step09_rho, step09_logrho, step09_log_expr.
    rewrite ln_exp.
    field; repeat split; try assumption; try lra; try nra.
  - exact (Hcomp_all tau).
  - exact Hcan.
  - exact (Hlog_all tau Htauabs).
  - exact (Hrho_all tau Htauabs).
  - exact Hweighted.
Qed.
