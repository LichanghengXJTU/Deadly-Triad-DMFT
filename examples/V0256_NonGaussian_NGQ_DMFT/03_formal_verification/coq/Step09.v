From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_rho (t x : R) : R :=
  (5 / 4) * exp (- ((9 / 32) * (x + (25 / 9) * t) ^ 2) + (25 / 18) * t ^ 2).

Definition Step09_C (B : R) : R :=
  (5 / 4) * exp ((25 / 18) * B ^ 2).

Theorem v0256_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R)
         (sigma_pi sigma_mu B_tau t x : R),
    0 < sigma_pi ->
    0 < sigma_mu ->
    sigma_pi < sigma_mu ->
    0 <= B_tau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= B_tau) ->
    ((x ^ 2) / 2 - ((t + sigma_mu * x) ^ 2) / (2 * sigma_pi ^ 2) =
       - ((sigma_mu ^ 2 - sigma_pi ^ 2) / (2 * sigma_pi ^ 2)) *
           (x + (sigma_mu / (sigma_mu ^ 2 - sigma_pi ^ 2)) * t) ^ 2 +
         t ^ 2 / (2 * (sigma_mu ^ 2 - sigma_pi ^ 2)))
    /\ ((1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2 =
          - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2)
    /\ (forall q, (q < Q)%nat ->
          Step09_rho (tau q) (xi q) <= Step09_C B_tau)
    /\ (sumN Q (fun q => wq q * Step09_rho (tau q) (xi q))
          <= Step09_C B_tau).
Proof.
  intros Q wq tau xi sigma_pi sigma_mu B_tau t x
         H_pi_pos H_mu_pos H_pi_lt_mu H_B_nonneg
         H_w_nonneg H_w_sum H_tau_bound.
  assert (Hrho_all : forall q, (q < Q)%nat ->
            Step09_rho (tau q) (xi q) <= Step09_C B_tau).
  { intros q Hq.
    pose proof (H_tau_bound q Hq) as Htau.
    assert (Htau_sq : tau q ^ 2 <= B_tau ^ 2)
      by (unfold Rabs in Htau; destruct (Rcase_abs (tau q)); nra).
    unfold Step09_rho, Step09_C.
    set (u := xi q + (25 / 9) * tau q).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hc1 : 0 <= (9 / 32 : R)) by lra.
    assert (Hpos_term : 0 <= (9 / 32) * u ^ 2)
      by (apply Rmult_le_pos; assumption).
    assert (Hneg : - ((9 / 32) * u ^ 2) <= 0) by lra.
    assert (Hc2 : 0 <= (25 / 18 : R)) by lra.
    assert (Htau_scaled : (25 / 18) * tau q ^ 2 <= (25 / 18) * B_tau ^ 2)
      by (apply Rmult_le_compat_l; [exact Hc2 | exact Htau_sq]).
    assert (Hexp_arg :
      - ((9 / 32) * u ^ 2) + (25 / 18) * tau q ^ 2
      <= (25 / 18) * B_tau ^ 2) by lra.
    assert (Hexp_le :
      exp (- ((9 / 32) * u ^ 2) + (25 / 18) * tau q ^ 2)
      <= exp ((25 / 18) * B_tau ^ 2)).
    { destruct (Rlt_le_dec
        (- ((9 / 32) * u ^ 2) + (25 / 18) * tau q ^ 2)
        ((25 / 18) * B_tau ^ 2)) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq :
          - ((9 / 32) * u ^ 2) + (25 / 18) * tau q ^ 2
          = (25 / 18) * B_tau ^ 2) by lra.
        rewrite Heq. right. reflexivity. }
    apply Rmult_le_compat_l.
    - lra.
    - exact Hexp_le.
  }
  repeat match goal with |- _ /\ _ => split end.
  - field; repeat split; try lra; try nra.
  - field; repeat split; try lra; try nra.
  - exact Hrho_all.
  - assert (Hdiff :
      0 <= sumN Q (fun q =>
        wq q * Step09_C B_tau - wq q * Step09_rho (tau q) (xi q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      replace (wq q * Step09_C B_tau - wq q * Step09_rho (tau q) (xi q))
        with (wq q * (Step09_C B_tau - Step09_rho (tau q) (xi q)))
        by ring.
      apply Rmult_le_pos.
      - exact (H_w_nonneg q Hq).
      - pose proof (Hrho_all q Hq); lra.
    }
    rewrite sumN_minus, sumN_scale_r, H_w_sum in Hdiff.
    lra.
Qed.
