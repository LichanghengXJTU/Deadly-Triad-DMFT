From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_delta (sig_mu sig_pi : R) : R := sig_mu ^ 2 - sig_pi ^ 2.

Definition Step09_log_rho (sig_mu sig_pi tau xi : R) : R :=
  ln (sig_mu / sig_pi)
  - (Step09_delta sig_mu sig_pi / (2 * sig_pi ^ 2)) *
      (xi + (sig_mu / Step09_delta sig_mu sig_pi) * tau) ^ 2
  + tau ^ 2 / (2 * Step09_delta sig_mu sig_pi).

Definition Step09_rho_bound (sig_mu sig_pi Btau : R) : R :=
  (sig_mu / sig_pi) *
    exp (Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi)).

Theorem v0172_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R)
         (sig_mu sig_pi Btau : R)
         (tau_arr xi_arr : nat -> R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    0 < sig_mu ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_arr q) <= Btau) ->
    ( (forall tau xi : R,
          xi ^ 2 / 2
          - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
          =
          - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
      /\ (forall xi tau : R,
          (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
          =
          - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
          + (25 / 18) * tau ^ 2)
      /\ (forall tau xi : R,
          Rabs tau <= Btau ->
          Step09_log_rho sig_mu sig_pi tau xi
          <= ln (sig_mu / sig_pi)
             + Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi))
      /\ (forall tau xi : R,
          Rabs tau <= Btau ->
          exp (Step09_log_rho sig_mu sig_pi tau xi)
          <= Step09_rho_bound sig_mu sig_pi Btau)
      /\ (sumN Q (fun q : nat =>
              wq q * exp (Step09_log_rho sig_mu sig_pi (tau_arr q) (xi_arr q)))
          <= Step09_rho_bound sig_mu sig_pi Btau)
    ).
Proof.
  intros Q wq sig_mu sig_pi Btau tau_arr xi_arr Hw Hw_nonneg Hmu Hpi Hlt HB Htau_all.
  assert (Hdelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Hdelta_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by (intro Hc; lra).
  assert (Hpi_nz : sig_pi <> 0) by (intro Hc; lra).
  assert (Hratio_pos : 0 < sig_mu / sig_pi) by
    (unfold Rdiv; apply Rmult_lt_0_compat;
       [exact Hmu | apply Rinv_0_lt_compat; exact Hpi]).
  assert (Hcomp :
    forall tau xi : R,
      xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      =
      - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
      + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros tau xi.
    field; repeat split; try assumption; try lra; try nra;
      try (intro Hc; lra); try (intro Hc; nra).
  }
  assert (Hcan :
    forall xi tau : R,
      (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
      =
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
      + (25 / 18) * tau ^ 2).
  { intros xi tau.
    field; repeat split; try lra; try nra;
      try (intro Hc; lra); try (intro Hc; nra).
  }
  assert (Hlog_bound :
    forall tau xi : R,
      Rabs tau <= Btau ->
      Step09_log_rho sig_mu sig_pi tau xi
      <= ln (sig_mu / sig_pi)
         + Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi)).
  { intros tau xi Htau.
    unfold Step09_log_rho.
    set (D := Step09_delta sig_mu sig_pi).
    set (u := xi + (sig_mu / D) * tau).
    set (A := D / (2 * sig_pi ^ 2)).
    assert (HD : 0 < D) by (unfold D, Step09_delta; exact Hdelta_pos).
    assert (HApos : 0 < A).
    { unfold A.
      unfold Rdiv.
      apply Rmult_lt_0_compat.
      - exact HD.
      - apply Rinv_0_lt_compat; nra.
    }
    assert (Hsq : tau ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Htau; destruct (Rcase_abs tau); nra).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (HA_le : 0 <= A) by lra.
    assert (HAu2 : 0 <= A * u ^ 2) by
      (apply Rmult_le_pos; [exact HA_le | exact Hu2]).
    assert (Hdiv : tau ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)) by
      (unfold Rdiv; apply Rmult_le_compat_r;
         [left; apply Rinv_0_lt_compat; lra | exact Hsq]).
    lra.
  }
  assert (Hrho_bound :
    forall tau xi : R,
      Rabs tau <= Btau ->
      exp (Step09_log_rho sig_mu sig_pi tau xi)
      <= Step09_rho_bound sig_mu sig_pi Btau).
  { intros tau xi Htau.
    set (L := Step09_log_rho sig_mu sig_pi tau xi).
    assert (HLU : L <= ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi)).
    { unfold L; apply Hlog_bound; exact Htau. }
    assert (HexpLE :
      exp L <= exp (ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi))).
    { destruct (Rlt_le_dec L (ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi))) as [Hlt2 | Hge2].
      - left; apply exp_increasing; exact Hlt2.
      - assert (Heq : L = ln (sig_mu / sig_pi) + Btau ^ 2 / (2 * Step09_delta sig_mu sig_pi)) by lra.
        rewrite Heq; right; reflexivity.
    }
    unfold Step09_rho_bound.
    rewrite exp_plus in HexpLE.
    assert (Hexp_log : exp (ln (sig_mu / sig_pi)) = sig_mu / sig_pi) by
      (apply exp_ln; exact Hratio_pos).
    rewrite Hexp_log in HexpLE.
    exact HexpLE.
  }
  assert (Hweighted :
    sumN Q (fun q : nat =>
      wq q * exp (Step09_log_rho sig_mu sig_pi (tau_arr q) (xi_arr q)))
    <= Step09_rho_bound sig_mu sig_pi Btau).
  { set (rho_bar := Step09_rho_bound sig_mu sig_pi Btau).
    assert (Hdiff :
      0 <= sumN Q (fun q : nat =>
             wq q * rho_bar
             - wq q * exp (Step09_log_rho sig_mu sig_pi (tau_arr q) (xi_arr q)))).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hw_nonneg; exact Hq).
      assert (Htauq : Rabs (tau_arr q) <= Btau) by (apply Htau_all; exact Hq).
      assert (Hrhoq :
        exp (Step09_log_rho sig_mu sig_pi (tau_arr q) (xi_arr q)) <= rho_bar).
      { unfold rho_bar; apply Hrho_bound; exact Htauq. }
      assert (Hmul :
        wq q * exp (Step09_log_rho sig_mu sig_pi (tau_arr q) (xi_arr q))
        <= wq q * rho_bar) by
        (apply Rmult_le_compat_l; [exact Hwq | exact Hrhoq]).
      lra.
    }
    rewrite (sumN_minus Q
      (fun q : nat => wq q * rho_bar)
      (fun q : nat => wq q * exp (Step09_log_rho sig_mu sig_pi (tau_arr q) (xi_arr q)))) in Hdiff.
    rewrite (sumN_scale_r Q rho_bar wq) in Hdiff.
    rewrite Hw in Hdiff.
    lra.
  }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hcomp.
  - exact Hcan.
  - exact Hlog_bound.
  - exact Hrho_bound.
  - exact Hweighted.
Qed.
