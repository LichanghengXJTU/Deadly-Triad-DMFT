From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step09_v0223_completion_identity :
  forall (xi tau sig_mu sig_pi : R),
    (0 < sig_pi)%R ->
    (sig_pi < sig_mu)%R ->
    - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
    - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
        (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
      + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)).
Proof.
  intros xi tau sig_mu sig_pi Hsp Hlt.
  assert (Hsp2 : 0 < sig_pi ^ 2) by nra.
  assert (HD : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
Qed.

Theorem v0223_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (sig_pi sig_mu Btau : R),
    (0 < sig_pi)%R ->
    (sig_pi < sig_mu)%R ->
    (0 <= Btau)%R ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (x0 t0 : R),
      - ((t0 + sig_mu * x0) ^ 2) / (2 * sig_pi ^ 2) + x0 ^ 2 / 2 =
      - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (x0 + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * t0) ^ 2
        + t0 ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\
    (forall (x0 t0 : R),
      (1 / 2) * x0 ^ 2 - (25 / 32) * (x0 + t0) ^ 2 =
      - (9 / 32) * (x0 + (25 / 9) * t0) ^ 2 + (25 / 18) * t0 ^ 2)
    /\
    (forall q, (q < Q)%nat ->
      (sig_mu / sig_pi) *
        exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)
      <=
      (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
    /\
    (sumN Q (fun q : nat =>
        wq q * ((sig_mu / sig_pi) *
          exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)))
      <=
      (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
Proof.
  intros Q wq tau xi sig_pi sig_mu Btau Hsp Hlt HB Hsum Hwq Hbnd.
  assert (HDpos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Hsp2pos : 0 < sig_pi ^ 2) by nra.
  assert (Hcrho_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat; lra. }
  assert (Hpoint :
    forall q, (q < Q)%nat ->
      (sig_mu / sig_pi) *
        exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)
      <=
      (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
  { intros q Hq.
    assert (Hcomp :=
      step09_v0223_completion_identity (xi q) (tau q) sig_mu sig_pi Hsp Hlt).
    set (u := xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q).
    fold u in Hcomp.
    set (Acoef := (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
    fold Acoef in Hcomp.
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hcoef_pos : 0 < Acoef).
    { unfold Acoef, Rdiv. apply Rmult_lt_0_compat.
      - exact HDpos.
      - apply Rinv_0_lt_compat; nra. }
    assert (Hterm : 0 <= Acoef * u ^ 2) by
      (apply Rmult_le_pos; [left; exact Hcoef_pos | exact Hu2]).
    assert (HEle :
      - ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2
      <=
      (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { rewrite Hcomp.
      replace ((- Acoef) * u ^ 2) with (- (Acoef * u ^ 2)) by ring.
      lra. }
    assert (Habs := Hbnd q Hq).
    assert (Hsq_tau : (tau q) ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Habs; destruct (Rcase_abs (tau q)); nra).
    assert (Hdiv :
      (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
      <=
      Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left; apply Rinv_0_lt_compat; nra.
      - exact Hsq_tau. }
    assert (HEleB :
      - ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2
      <=
      Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) by lra.
    assert (Hexp_le :
      exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)
      <=
      exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    { destruct (Rlt_le_dec
          (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)
          (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) as [HltE | HgeE].
      - left; apply exp_increasing; exact HltE.
      - assert (HEqE :
          - ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2
          =
          Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) by lra.
        rewrite HEqE; right; reflexivity. }
    apply Rmult_le_compat_l.
    - left; exact Hcrho_pos.
    - exact Hexp_le. }
  repeat match goal with |- _ /\ _ => split end.
  - intros x0 t0.
    exact (step09_v0223_completion_identity x0 t0 sig_mu sig_pi Hsp Hlt).
  - intros x0 t0.
    field; repeat split; try lra; try nra.
  - exact Hpoint.
  - assert (Hdiff :
      0 <= sumN Q (fun q : nat =>
        wq q * ((sig_mu / sig_pi) *
          exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
        - wq q * ((sig_mu / sig_pi) *
          exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hwq q Hq) as Hw_nonneg.
      pose proof (Hpoint q Hq) as Hrho_le.
      assert (Hprod :
        wq q * ((sig_mu / sig_pi) *
          exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2))
        <=
        wq q * ((sig_mu / sig_pi) *
          exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))).
      { apply Rmult_le_compat_l; [exact Hw_nonneg | exact Hrho_le]. }
      lra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
