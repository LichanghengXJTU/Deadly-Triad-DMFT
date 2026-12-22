From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0050_ngq_step09_compact_measure_pole_elimination :
  forall (sig_pi sig_mu Delta tau xi B_tau : R)
         (Qn : nat) (wq : nat -> R) (C M : R),
    0 < sig_pi ->
    Delta = sig_mu ^ 2 - sig_pi ^ 2 ->
    0 < Delta ->
    Rabs tau <= B_tau ->
    sumN Qn wq = 1 ->
    C <= M ->
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) =
       - ((Delta / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / Delta) * tau) ^ 2) +
       tau ^ 2 / (2 * Delta)) /\
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
       - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) +
       (25 / 18) * tau ^ 2) /\
    (ln (sig_mu / sig_pi) +
       (- ((Delta / (2 * sig_pi ^ 2)) *
             (xi + (sig_mu / Delta) * tau) ^ 2) +
          tau ^ 2 / (2 * Delta)) <=
       ln (sig_mu / sig_pi) + B_tau ^ 2 / (2 * Delta)) /\
    (sumN Qn (fun q : nat => wq q * C) <= M).
Proof.
  intros sig_pi sig_mu Delta tau xi B_tau Qn wq C M
         Hpi HeqDelta HDelta Habs Hw HCM.
  repeat match goal with |- _ /\ _ => split end.

  - (* General completion of squares. *)
    assert (Hpi_nz : sig_pi <> 0) by lra.
    assert (Hpi2_pos : 0 < sig_pi ^ 2).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      apply Rmult_lt_0_compat; lra. }
    assert (Hpi2_nz : sig_pi ^ 2 <> 0) by
      (apply Rgt_not_eq; exact Hpi2_pos).
    assert (Hden_nz : 2 * sig_pi ^ 2 <> 0) by
      (apply Rgt_not_eq; lra).
    assert (HD_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by
      (rewrite <- HeqDelta; apply Rgt_not_eq; exact HDelta).
    rewrite HeqDelta.
    field; repeat split; try assumption; try lra; try nra.

  - (* Canonical sigma_pi = 4/5, sigma_mu = 1 identity with -9/32. *)
    field; repeat split; try lra; try nra.

  - (* Supremum / bounded log-importance upper bound. *)
    assert (Hsq : tau ^ 2 <= B_tau ^ 2) by
      (unfold Rabs in Habs; destruct (Rcase_abs tau); nra).
    assert (Hpi2_pos : 0 < sig_pi ^ 2).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      apply Rmult_lt_0_compat; lra. }
    assert (Hc_le : 0 <= Delta / (2 * sig_pi ^ 2)).
    { unfold Rdiv. apply Rmult_le_pos.
      - lra.
      - left. apply Rinv_0_lt_compat. lra. }
    set (u := xi + (sig_mu / Delta) * tau).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hprod : 0 <= (Delta / (2 * sig_pi ^ 2)) * u ^ 2) by
      (apply Rmult_le_pos; [exact Hc_le | exact Hu2]).
    assert (Hneg : - ((Delta / (2 * sig_pi ^ 2)) * u ^ 2) <= 0)
      by lra.
    assert (Hdiv : tau ^ 2 / (2 * Delta) <= B_tau ^ 2 / (2 * Delta)).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. lra.
      - exact Hsq. }
    lra.

  - (* Weighted particle-mixture upper bound using sumN. *)
    rewrite sumN_scale_r, Hw, Rmult_1_l.
    exact HCM.
Qed.
