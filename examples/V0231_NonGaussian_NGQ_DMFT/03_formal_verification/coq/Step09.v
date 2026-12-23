From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0231_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq fq : nat -> R) (tau xi sig_mu sig_pi B_tau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> fq q <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2)) ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    Rabs tau <= B_tau ->
    ( - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\ ( (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
         = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
           + (25 / 18) * tau ^ 2 )
    /\ ( - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
         <= B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\ ( sumN Q (fun q => wq q * fq q)
         <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2) ).
Proof.
  intros Q wq fq tau xi sig_mu sig_pi B_tau Hsum Hw Hf Hspi Hsmu Htau.
  assert (HDpos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Hspi_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hspi).
  assert (HD_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact HDpos).
  assert (Hgen :
    - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; lra). }
  assert (Hcanon :
    (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
      = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
        + (25 / 18) * tau ^ 2).
  { field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; lra). }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hgen.
  - exact Hcanon.
  - rewrite Hgen.
    assert (Hsq_nonneg : forall y : R, 0 <= y ^ 2) by (intro y; nra).
    set (u := xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau).
    assert (Hu2 : 0 <= u ^ 2) by (apply Hsq_nonneg).
    assert (Hk : 0 <= (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
    { unfold Rdiv; left; apply Rmult_lt_0_compat;
        [exact HDpos | apply Rinv_0_lt_compat; nra]. }
    assert (Hku :
      0 <= ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) * u ^ 2).
    { apply Rmult_le_pos; assumption. }
    assert (Hsq : tau ^ 2 <= B_tau ^ 2).
    { unfold Rabs in Htau; destruct (Rcase_abs tau); nra. }
    assert (Hdiv :
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        <= B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { unfold Rdiv; apply Rmult_le_compat_r;
        [left; apply Rinv_0_lt_compat; lra | exact Hsq]. }
    lra.
  - assert (Hdiff :
      0 <= sumN Q (fun q =>
             wq q * ((5 / 4) * exp ((25 / 18) * B_tau ^ 2)) - wq q * fq q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq := Hw q Hq).
      assert (Hfq := Hf q Hq).
      rewrite <- Rmult_minus_distr_l.
      apply Rmult_le_pos; [exact Hwq | lra]. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
Qed.
