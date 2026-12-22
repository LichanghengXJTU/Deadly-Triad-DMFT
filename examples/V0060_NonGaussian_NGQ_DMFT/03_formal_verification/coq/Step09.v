From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0060_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq rho : nat -> R)
         (tau xi B_tau sig_pi sig_mu Delta : R),
    sig_pi <> 0 ->
    Delta = sig_mu ^ 2 - sig_pi ^ 2 ->
    Delta <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> 0 < rho q) ->
    (forall q, (q < Q)%nat ->
       rho q <= (5 / 4) * exp (25 * B_tau ^ 2 / 18)) ->
    ( (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
         = - ((Delta / (2 * sig_pi ^ 2)) *
               (xi + (sig_mu / Delta) * tau) ^ 2)
           + tau ^ 2 / (2 * Delta))
      /\ (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
            = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
              + (25 / 18) * tau ^ 2)
      /\ (0 <= sumN Q (fun q => wq q * rho q)
          /\ sumN Q (fun q => wq q * rho q)
             <= (5 / 4) * exp (25 * B_tau ^ 2 / 18)) ).
Proof.
  intros Q wq rho tau xi B_tau sig_pi sig_mu Delta
         Hspi HDelta HDelta_nz Hsum Hw_nn Hrho_pos Hrho_le.
  repeat match goal with |- _ /\ _ => split end.
  - subst Delta.
    assert (Hspi_sq_nz : sig_pi ^ 2 <> 0).
    { intro Hs. apply Hspi.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in Hs by ring.
      destruct (Rmult_integral sig_pi sig_pi Hs) as [Hz | Hz]; exact Hz. }
    assert (Hspi_den : 2 * sig_pi ^ 2 <> 0).
    { intro Hc.
      destruct (Rmult_integral 2 (sig_pi ^ 2) Hc) as [H2 | Hs].
      - lra.
      - exact (Hspi_sq_nz Hs). }
    assert (Hdelta_den : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0).
    { intro Hc.
      destruct (Rmult_integral 2 (sig_mu ^ 2 - sig_pi ^ 2) Hc)
        as [H2 | HD].
      - lra.
      - exact (HDelta_nz HD). }
    field; repeat split; try assumption;
      try exact Hspi_den; try exact Hdelta_den; try lra; try nra.
  - field; repeat split; try lra; try nra.
  - apply sumN_nonneg_base; intros q Hq.
    specialize (Hw_nn q Hq). specialize (Hrho_pos q Hq).
    apply Rmult_le_pos; [exact Hw_nn | lra].
  - set (Crho := (5 / 4) * exp (25 * B_tau ^ 2 / 18)) in *.
    assert (Hdiff : 0 <= sumN Q (fun q =>
        wq q * Crho - wq q * rho q)).
    { apply sumN_nonneg_base; intros q Hq.
      specialize (Hw_nn q Hq). specialize (Hrho_le q Hq).
      replace (wq q * Crho - wq q * rho q)
        with (wq q * (Crho - rho q)) by ring.
      apply Rmult_le_pos; [exact Hw_nn | lra]. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
