From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0228_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq f : nat -> R) (tau xi sig_mu sig_pi C : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    0 < sig_pi ->
    0 < sig_mu ->
    0 < sig_mu ^ 2 - sig_pi ^ 2 ->
    (forall q, (q < Q)%nat -> f q <= C) ->
    ( - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\
    ( ln (sig_mu / sig_pi)
        - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = ln (sig_mu / sig_pi)
        - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\
    ( xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      = - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2 )
    /\
    ( sumN Q (fun q => wq q * f q) <= C ).
Proof.
  intros Q wq f tau xi sig_mu sig_pi C HQw Hwq Hspi Hsm Hdelta Hf.
  repeat match goal with |- _ /\ _ => split end.
  - field; (repeat match goal with |- _ /\ _ => split end);
      try lra; try nra; try (apply Rgt_not_eq; nra).
  - field; (repeat match goal with |- _ /\ _ => split end);
      try lra; try nra; try (apply Rgt_not_eq; nra).
  - field; (repeat match goal with |- _ /\ _ => split end);
      try lra; try nra; try (apply Rgt_not_eq; nra).
  - assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwq q Hq).
      specialize (Hf q Hq).
      nra. }
    rewrite sumN_minus, sumN_scale_r, HQw in Hdiff.
    lra.
Qed.
