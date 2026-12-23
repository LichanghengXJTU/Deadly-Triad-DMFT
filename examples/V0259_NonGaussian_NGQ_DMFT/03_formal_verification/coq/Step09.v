From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step09_v0259_general_log_rho_square :
  forall xi tau sig_mu sig_pi D : R,
    0 < sig_pi ->
    0 < D ->
    D = sig_mu ^ 2 - sig_pi ^ 2 ->
    - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
    = - (D / (2 * sig_pi ^ 2)) * (xi + (sig_mu / D) * tau) ^ 2
      + tau ^ 2 / (2 * D).
Proof.
  intros xi tau sig_mu sig_pi D Hsigpi HD HeqD.
  subst D.
  field; try nra; try lra; try (apply Rgt_not_eq; nra).
Qed.

Lemma step09_v0259_canonical_identity :
  forall xi tau : R,
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
    = - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
      + (25 / 18) * tau ^ 2.
Proof.
  intros xi tau.
  field; try lra.
Qed.

Lemma step09_v0259_canonical_bound :
  forall xi tau Btau : R,
    0 <= Btau ->
    Rabs tau <= Btau ->
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
    <= (25 / 18) * Btau ^ 2.
Proof.
  intros xi tau Btau HB Habs.
  rewrite step09_v0259_canonical_identity.
  set (u := xi + (25 / 9) * tau).
  set (A := (9 / 32) * u ^ 2).
  set (T := (25 / 18) * tau ^ 2).
  set (C := (25 / 18) * Btau ^ 2).
  assert (Htau_sq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau); nra. }
  assert (Hu2 : 0 <= u ^ 2) by nra.
  assert (Hc9 : 0 <= 9 / 32).
  { unfold Rdiv. apply Rmult_le_pos; [lra | apply Rlt_le; apply Rinv_0_lt_compat; lra]. }
  assert (Hprod : 0 <= A).
  { unfold A. apply Rmult_le_pos; [exact Hc9 | exact Hu2]. }
  assert (Hneg : - A <= 0) by lra.
  assert (Hc25 : 0 <= 25 / 18).
  { unfold Rdiv. apply Rmult_le_pos; [lra | apply Rlt_le; apply Rinv_0_lt_compat; lra]. }
  assert (HtauB : T <= C).
  { unfold T, C. apply Rmult_le_compat_l; [exact Hc25 | exact Htau_sq]. }
  lra.
Qed.

Theorem v0259_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau_b : nat -> R)
         (sig_mu sig_pi D Btau : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    0 < sig_pi ->
    0 < D ->
    D = sig_mu ^ 2 - sig_pi ^ 2 ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> Rabs (tau_b q) <= Btau) ->
    ((forall xi0 tau0 : R,
        - (tau0 + sig_mu * xi0) ^ 2 / (2 * sig_pi ^ 2) + xi0 ^ 2 / 2
        = - (D / (2 * sig_pi ^ 2)) * (xi0 + (sig_mu / D) * tau0) ^ 2
          + tau0 ^ 2 / (2 * D))
     /\ (forall xi0 tau0 : R,
          xi0 ^ 2 / 2 - (25 / 32) * (xi0 + tau0) ^ 2
          = - (9 / 32) * (xi0 + (25 / 9) * tau0) ^ 2
            + (25 / 18) * tau0 ^ 2)
     /\ (forall xi0 tau0 : R,
          Rabs tau0 <= Btau ->
          xi0 ^ 2 / 2 - (25 / 32) * (xi0 + tau0) ^ 2
          <= (25 / 18) * Btau ^ 2)
     /\ sumN Q
           (fun q => wq q *
              (xi q ^ 2 / 2 - (25 / 32) * (xi q + tau_b q) ^ 2))
         <= (25 / 18) * Btau ^ 2).
Proof.
  intros Q wq xi tau_b sig_mu sig_pi D Btau Hwn Hwsum
         Hsigpi HD HeqD HB Htau.
  repeat match goal with |- _ /\ _ => split end.
  - intros xi0 tau0.
    apply step09_v0259_general_log_rho_square; assumption.
  - intros xi0 tau0.
    apply step09_v0259_canonical_identity.
  - intros xi0 tau0 Habs.
    apply step09_v0259_canonical_bound; assumption.
  - set (C := (25 / 18) * Btau ^ 2).
    assert (Hpoint : forall q, (q < Q)%nat ->
        xi q ^ 2 / 2 - (25 / 32) * (xi q + tau_b q) ^ 2 <= C).
    { intros q Hq. unfold C.
      apply step09_v0259_canonical_bound.
      - exact HB.
      - apply Htau; exact Hq. }
    assert (Hdiff : 0 <= sumN Q (fun q =>
        wq q * C - wq q * (xi q ^ 2 / 2 - (25 / 32) * (xi q + tau_b q) ^ 2))).
    { apply sumN_nonneg_base. intros q Hq.
      specialize (Hwn q Hq). specialize (Hpoint q Hq).
      assert (Hle : wq q * (xi q ^ 2 / 2 - (25 / 32) * (xi q + tau_b q) ^ 2) <= wq q * C).
      { apply Rmult_le_compat_l; [exact Hwn | exact Hpoint]. }
      lra. }
    rewrite sumN_minus in Hdiff.
    rewrite (sumN_scale_r Q C wq) in Hdiff.
    rewrite Hwsum in Hdiff.
    replace (1 * C) with C in Hdiff by ring.
    lra.
Qed.
