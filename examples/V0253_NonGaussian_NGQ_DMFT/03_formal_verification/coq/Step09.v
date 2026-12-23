From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0253_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_f : nat -> R)
         (xi sig_pi sig_mu Btau tau0 : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau_f q) <= Btau) ->
    0 <= Btau ->
    0 < sig_pi ->
    0 < sig_mu ^ 2 - sig_pi ^ 2 ->
    ( - ((tau0 + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau0) ^ 2) +
        tau0 ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
    /\
      (xi ^ 2 / 2 - (25 / 32) * (xi + tau0) ^ 2 =
       - ((9 / 32) * (xi + (25 / 9) * tau0) ^ 2) +
         (25 / 18) * tau0 ^ 2)
    /\
      (forall q, (q < Q)%nat ->
         xi ^ 2 / 2 - (25 / 32) * (xi + tau_f q) ^ 2 <=
         (25 / 18) * Btau ^ 2)
    /\
      sumN Q (fun q => wq q * (xi ^ 2 / 2 - (25 / 32) * (xi + tau_f q) ^ 2))
        <= (25 / 18) * Btau ^ 2 ).
Proof.
  intros Q wq tau_f xi sig_pi sig_mu Btau tau0 Hsum Hw Htau_abs HBpos Hspi HD.
  assert (Hgen : forall t x : R,
      - ((t + sig_mu * x) ^ 2) / (2 * sig_pi ^ 2) + x ^ 2 / 2 =
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (x + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * t) ^ 2) +
        t ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros t x.
    field; repeat split; try lra; try (apply Rgt_not_eq; nra). }
  assert (Hcanon : forall t x : R,
      x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
      - ((9 / 32) * (x + (25 / 9) * t) ^ 2) + (25 / 18) * t ^ 2).
  { intros t x.
    field; repeat split; try lra; try (apply Rgt_not_eq; nra). }
  assert (Hpoint : forall q : nat, (q < Q)%nat ->
      xi ^ 2 / 2 - (25 / 32) * (xi + tau_f q) ^ 2 <=
      (25 / 18) * Btau ^ 2).
  { intros q Hq.
    rewrite (Hcanon (tau_f q) xi).
    set (u := xi + (25 / 9) * tau_f q).
    assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
    assert (H932 : 0 <= (9 / 32 : R)).
    { unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
    assert (Hprod : 0 <= (9 / 32) * u ^ 2) by (apply Rmult_le_pos; assumption).
    assert (Hneg : - ((9 / 32) * u ^ 2) <= 0) by lra.
    pose proof (Htau_abs q Hq) as Habs.
    assert (Htau2 : tau_f q ^ 2 <= Btau ^ 2)
      by (unfold Rabs in Habs; destruct (Rcase_abs (tau_f q)); nra).
    assert (H2518 : 0 <= (25 / 18 : R)).
    { unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
    assert (Hscale : (25 / 18) * tau_f q ^ 2 <= (25 / 18) * Btau ^ 2).
    { apply Rmult_le_compat_l; [exact H2518 | exact Htau2]. }
    lra.
  }
  repeat match goal with |- _ /\ _ => split end.
  - exact (Hgen tau0 xi).
  - exact (Hcanon tau0 xi).
  - exact Hpoint.
  - assert (Hdiff :
      0 <= sumN Q (fun q : nat =>
             wq q * ((25 / 18) * Btau ^ 2) -
             wq q * (xi ^ 2 / 2 - (25 / 32) * (xi + tau_f q) ^ 2))).
    { apply sumN_nonneg_base; intros q Hq.
      pose proof (Hw q Hq) as Hwq.
      pose proof (Hpoint q Hq) as Hpq.
      rewrite <- Rmult_minus_distr_l.
      apply Rmult_le_pos; [exact Hwq | lra].
    }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
