From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0164_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq rho_q : nat -> R)
         (xi tau sig_mu sig_pi B_tau rho_max : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> 0 <= rho_q q <= rho_max) ->
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) =
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
         tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\ (xi ^ 2 / 2 - 25 * (xi + tau) ^ 2 / 32 =
          - 9 * (xi + 25 * tau / 9) ^ 2 / 32 + 25 * tau ^ 2 / 18)
    /\ (sumN Q (fun q => wq q * rho_q q) <= rho_max).
Proof.
  intros Q wq rho_q xi tau sig_mu sig_pi B_tau rho_max
         Hspi_pos Hmu_gt Hsum Hw_nonneg Hrho_bd.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - assert (Hspi : sig_pi <> 0) by lra.
    assert (Hspi2 : sig_pi ^ 2 <> 0).
    { intro Hsq. apply Hspi. nra. }
    assert (Hpow : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
    assert (HDelta : sig_mu ^ 2 - sig_pi ^ 2 <> 0)
      by (apply Rgt_not_eq; exact Hpow).
    assert (Hspi2den : 2 * sig_pi ^ 2 <> 0).
    { intro Hden. apply Hspi2. lra. }
    assert (H2Delta : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0).
    { intro Hden. apply HDelta. lra. }
    field; repeat split; try lra; try nra; try assumption.
  - field; repeat split; try lra; try nra.
  - assert (Hdiff :
              0 <= sumN Q (fun q => wq q * rho_max - wq q * rho_q q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hw_nonneg q Hq).
      specialize (Hrho_bd q Hq).
      destruct Hrho_bd as [Hrho0 Hrhole].
      nra. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
Qed.
