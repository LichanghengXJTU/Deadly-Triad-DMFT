From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_D (sig_pi sig_mu : R) : R :=
  sig_mu ^ 2 - sig_pi ^ 2.

Definition step09_log_quad (sig_pi sig_mu tau x : R) : R :=
  x ^ 2 / 2 - (tau + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2).

Definition step09_rho (sig_pi sig_mu tau x : R) : R :=
  (sig_mu / sig_pi) * exp (step09_log_quad sig_pi sig_mu tau x).

Definition step09_Crho (sig_pi sig_mu Btau : R) : R :=
  (sig_mu / sig_pi) * exp (Btau ^ 2 / (2 * step09_D sig_pi sig_mu)).

Theorem v0258_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R)
         (sig_pi sig_mu tau Btau : R) (xi : nat -> R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    Rabs tau <= Btau ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall x : R,
       x ^ 2 / 2 - (tau + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2)
       = - ((step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)) *
              (x + (sig_mu / step09_D sig_pi sig_mu) * tau) ^ 2)
         + tau ^ 2 / (2 * step09_D sig_pi sig_mu))
    /\ (forall x : R,
       x ^ 2 / 2 - (25 / 32) * (x + tau) ^ 2
       = - ((9 / 32) * (x + (25 / 9) * tau) ^ 2)
         + (25 / 18) * tau ^ 2)
    /\ (forall q : nat, (q < Q)%nat ->
         0 < step09_rho sig_pi sig_mu tau (xi q))
    /\ (forall q : nat, (q < Q)%nat ->
         step09_rho sig_pi sig_mu tau (xi q) <=
         step09_Crho sig_pi sig_mu Btau)
    /\ sumN Q (fun q : nat =>
         wq q * step09_rho sig_pi sig_mu tau (xi q))
       <= step09_Crho sig_pi sig_mu Btau.
Proof.
  intros Q wq sig_pi sig_mu tau Btau xi Hspi_pos Hspi_lt_mu HBtau_nonneg Habs_tau Hsum Hw_nonneg.

  assert (Hmu_pos : 0 < sig_mu) by lra.
  assert (HD_pos : 0 < step09_D sig_pi sig_mu) by (unfold step09_D; nra).

  assert (Htau_sq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs_tau.
    destruct (Rcase_abs tau); nra. }

  assert (Hcomp : forall x : R,
       x ^ 2 / 2 - (tau + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2)
       = - ((step09_D sig_pi sig_mu / (2 * sig_pi ^ 2)) *
              (x + (sig_mu / step09_D sig_pi sig_mu) * tau) ^ 2)
         + tau ^ 2 / (2 * step09_D sig_pi sig_mu)).
  { intros x.
    unfold step09_D.
    field; repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try (apply Rgt_not_eq; nra). }

  assert (Hcanon : forall x : R,
       x ^ 2 / 2 - (25 / 32) * (x + tau) ^ 2
       = - ((9 / 32) * (x + (25 / 9) * tau) ^ 2)
         + (25 / 18) * tau ^ 2).
  { intros x.
    field; repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try (apply Rgt_not_eq; nra). }

  assert (Hratio_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv.
    apply Rmult_lt_0_compat.
    - exact Hmu_pos.
    - apply Rinv_0_lt_compat; exact Hspi_pos. }

  assert (Hrho_bound_all : forall x : R,
       step09_rho sig_pi sig_mu tau x <= step09_Crho sig_pi sig_mu Btau).
  { intros x.
    unfold step09_rho, step09_Crho, step09_log_quad.
    rewrite (Hcomp x).
    set (D := step09_D sig_pi sig_mu).
    remember (x + (sig_mu / D) * tau) as u.
    assert (HD : 0 < D) by (unfold D; exact HD_pos).
    assert (Hc_nonneg : 0 <= D / (2 * sig_pi ^ 2)).
    { unfold Rdiv.
      apply Rmult_le_pos.
      - left; exact HD.
      - left; apply Rinv_0_lt_compat; nra. }
    assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
    assert (Hcu_nonneg : 0 <= (D / (2 * sig_pi ^ 2)) * u ^ 2)
      by (apply Rmult_le_pos; assumption).
    assert (Hlog_le_tau :
        - ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D)
        <= tau ^ 2 / (2 * D)) by lra.
    assert (Htau_div_le : tau ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left; apply Rinv_0_lt_compat; nra.
      - exact Htau_sq. }
    assert (Hlog_le_B :
        - ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D)
        <= Btau ^ 2 / (2 * D)) by lra.
    assert (Hexp_le :
        exp (- ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D))
        <= exp (Btau ^ 2 / (2 * D))).
    { destruct (Rlt_le_dec
          (- ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D))
          (Btau ^ 2 / (2 * D))) as [Hlt | Hnlt].
      - left; apply exp_increasing; exact Hlt.
      - assert (Heq :
            - ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D)
            = Btau ^ 2 / (2 * D)) by lra.
        rewrite Heq; right; reflexivity. }
    apply Rmult_le_compat_l.
    - left; exact Hratio_pos.
    - exact Hexp_le. }

  repeat match goal with |- _ /\ _ => split end.

  - exact Hcomp.
  - exact Hcanon.
  - intros q Hq.
    unfold step09_rho.
    apply Rmult_lt_0_compat.
    + exact Hratio_pos.
    + apply exp_pos.
  - intros q Hq.
    apply Hrho_bound_all.
  - assert (Hdiff : 0 <= sumN Q (fun q : nat =>
        wq q * step09_Crho sig_pi sig_mu Btau
        - wq q * step09_rho sig_pi sig_mu tau (xi q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hw_nonneg q Hq) as Hwq.
      pose proof (Hrho_bound_all (xi q)) as Hrq.
      nra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
