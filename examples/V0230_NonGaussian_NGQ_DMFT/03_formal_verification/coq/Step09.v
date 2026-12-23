From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0230_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (sigpi sigmu tau xi Btau : R),
    0 < sigpi ->
    0 < sigmu ->
    0 < sigmu ^ 2 - sigpi ^ 2 ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (
      - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
      =
      - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
          (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2
      + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
    )
    /\
    (
      xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      =
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2
    )
    /\
    (
      forall (f : nat -> R) (C : R),
        (forall q : nat, (q < Q)%nat -> f q <= C) ->
        sumN Q (fun q : nat => wq q * f q) <= C
    )
    /\
    (
      forall sigma : R,
        sigma <> 0 ->
        - ((tau + sigma * xi) ^ 2) / (2 * sigma ^ 2) + xi ^ 2 / 2
        = - tau ^ 2 / (2 * sigma ^ 2) - tau * xi / sigma
    )
    /\
    (
      Rabs tau <= Btau ->
      (sigmu / sigpi) *
        exp (- ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2)
      <=
      (sigmu / sigpi) *
        exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
    ).
Proof.
  intros Q wq sigpi sigmu tau xi Btau Hsigpi Hsigmu HD HB Hwn Hwsum.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - assert (Hspi_nz : sigpi <> 0) by (intro Hc; lra).
    assert (Hspi2_nz : sigpi ^ 2 <> 0).
    { replace (sigpi ^ 2) with (sigpi * sigpi) by ring.
      intro Hc. destruct (Rmult_integral _ _ Hc) as [H0 | H0]; contradiction. }
    assert (H2spi2_nz : 2 * sigpi ^ 2 <> 0) by (intro Hc; apply Hspi2_nz; lra).
    assert (HD_nz : sigmu ^ 2 - sigpi ^ 2 <> 0) by (intro Hc; lra).
    assert (H2D_nz : 2 * (sigmu ^ 2 - sigpi ^ 2) <> 0) by (intro Hc; lra).
    field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try lra; try nra.
  - intros f C Hf.
    assert (Hdiff :
      0 <= sumN Q (fun q : nat => wq q * C - wq q * f q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hwn q Hq).
      specialize (Hf q Hq).
      nra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hwsum in Hdiff.
    lra.
  - intros sigma Hsigma.
    assert (Hsig2_nz : sigma ^ 2 <> 0).
    { replace (sigma ^ 2) with (sigma * sigma) by ring.
      intro Hc. destruct (Rmult_integral _ _ Hc) as [H0 | H0]; contradiction. }
    assert (H2sig2_nz : 2 * sigma ^ 2 <> 0) by (intro Hc; apply Hsig2_nz; lra).
    field; repeat split; try assumption; try lra; try nra.
  - intros Htau.
    assert (Hspi_nz : sigpi <> 0) by (intro Hc; lra).
    assert (Hspi2_nz : sigpi ^ 2 <> 0).
    { replace (sigpi ^ 2) with (sigpi * sigpi) by ring.
      intro Hc. destruct (Rmult_integral _ _ Hc) as [H0 | H0]; contradiction. }
    assert (H2spi2_nz : 2 * sigpi ^ 2 <> 0) by (intro Hc; apply Hspi2_nz; lra).
    assert (HD_nz : sigmu ^ 2 - sigpi ^ 2 <> 0) by (intro Hc; lra).
    assert (H2D_nz : 2 * (sigmu ^ 2 - sigpi ^ 2) <> 0) by (intro Hc; lra).
    set (u := xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau).
    assert (Hu : 0 <= u ^ 2) by nra.
    assert (Hcoeff :
      0 <= (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
    { unfold Rdiv. left. apply Rmult_lt_0_compat.
      - exact HD.
      - apply Rinv_0_lt_compat. nra. }
    assert (Hcomp_u :
      - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
      = - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2
        + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { unfold u. field; repeat split; try assumption; try lra; try nra. }
    assert (Hsq : tau ^ 2 <= Btau ^ 2).
    { unfold Rabs in Htau. destruct (Rcase_abs tau) as [Hneg | Hnonneg]; nra. }
    assert (Hdiv :
      tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
      <= Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { unfold Rdiv. apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. lra.
      - exact Hsq. }
    assert (Hprod_u :
      0 <= ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2).
    { apply Rmult_le_pos.
      - exact Hcoeff.
      - exact Hu. }
    assert (Hlog_le :
      - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
      <= Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { rewrite Hcomp_u. lra. }
    assert (Hexp :
      exp (- ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2)
      <= exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
    { destruct (Rlt_le_dec
          (- ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2)
          (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) as [Hlt | Hge].
      - apply Rlt_le. apply exp_increasing. exact Hlt.
      - assert (Heq :
          - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
          = Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) by lra.
        rewrite Heq. apply Rle_refl. }
    apply Rmult_le_compat_l.
    + left. unfold Rdiv. apply Rmult_lt_0_compat.
      * exact Hsigmu.
      * apply Rinv_0_lt_compat. exact Hsigpi.
    + exact Hexp.
Qed.
