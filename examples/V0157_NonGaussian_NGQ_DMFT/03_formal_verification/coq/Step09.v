From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0157_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (sigpi sigmu Btau : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    0 < sigpi ->
    sigpi < sigmu ->
    0 <= Btau ->
    (forall tau xi : R,
      - (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2 =
      - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
          (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2)
      + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) /\
    (forall tau xi : R,
      (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2) /\
    (forall tau xi : R,
      Rabs tau <= Btau ->
      0 < (sigmu / sigpi) *
            exp (- (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2)) /\
    (forall tau xi : R,
      Rabs tau <= Btau ->
      (sigmu / sigpi) *
        exp (- (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2) <=
      (sigmu / sigpi) *
        exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) /\
    (forall (rho : nat -> R) (Cbound : R),
      (forall q, (q < Q)%nat -> rho q <= Cbound) ->
      sumN Q (fun q => wq q * rho q) <= Cbound).
Proof.
  intros Q wq sigpi sigmu Btau Hwpos Hwsum Hpi Hlt HB.
  repeat match goal with |- _ /\ _ => split end.
  - intros tau xi.
    assert (Hpinz : sigpi <> 0) by (apply Rgt_not_eq; exact Hpi).
    assert (HDpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    assert (HDnz : sigmu ^ 2 - sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact HDpos).
    assert (Hsig2pos : 0 < sigpi ^ 2) by nra.
    assert (Hsig2nz : sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2pos).
    assert (Hden1pos : 0 < 2 * sigpi ^ 2) by nra.
    assert (Hden1nz : 2 * sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hden1pos).
    assert (Hden2pos : 0 < 2 * (sigmu ^ 2 - sigpi ^ 2)) by nra.
    assert (Hden2nz : 2 * (sigmu ^ 2 - sigpi ^ 2) <> 0) by (apply Rgt_not_eq; exact Hden2pos).
    field; repeat split; try lra; try nra; try assumption.
  - intros tau xi.
    field; repeat split; try lra; try nra.
  - intros tau xi Htauabs.
    assert (Hratio_pos : 0 < sigmu / sigpi).
    {
      unfold Rdiv.
      apply Rmult_lt_0_compat; [ lra | apply Rinv_0_lt_compat; exact Hpi ].
    }
    apply Rmult_lt_0_compat; [ exact Hratio_pos | apply exp_pos ].
  - intros tau xi Htauabs.
    assert (Hpinz : sigpi <> 0) by (apply Rgt_not_eq; exact Hpi).
    assert (HDpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    assert (HDnz : sigmu ^ 2 - sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact HDpos).
    assert (Hsig2pos : 0 < sigpi ^ 2) by nra.
    assert (Hsig2nz : sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2pos).
    assert (Hden1pos : 0 < 2 * sigpi ^ 2) by nra.
    assert (Hden1nz : 2 * sigpi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hden1pos).
    assert (Hden2pos : 0 < 2 * (sigmu ^ 2 - sigpi ^ 2)) by nra.
    assert (Hden2nz : 2 * (sigmu ^ 2 - sigpi ^ 2) <> 0) by (apply Rgt_not_eq; exact Hden2pos).
    assert (Hcomp :
      - (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2 =
      - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
          (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2)
      + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
      by (field; repeat split; try lra; try nra; try assumption).
    assert (Hsq : tau ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Htauabs; destruct (Rcase_abs tau); nra).
    assert (Hexp_le :
      - (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2 <=
      Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    {
      rewrite Hcomp.
      set (u := xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau).
      assert (Hu2 : 0 <= u ^ 2) by nra.
      assert (Hk : 0 <= (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
      {
        unfold Rdiv.
        apply Rmult_le_pos.
        - apply Rlt_le; exact HDpos.
        - apply Rlt_le; apply Rinv_0_lt_compat; nra.
      }
      assert (Hku_nonneg :
        0 <= ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2) by
        (apply Rmult_le_pos; [exact Hk | exact Hu2]).
      assert (Hneg :
        - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2) <= 0).
      {
        rewrite <- Ropp_0.
        apply Ropp_le_contravar.
        exact Hku_nonneg.
      }
      assert (Hle_aux_pre :
        - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2) +
          tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
        0 + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) by
        (apply Rplus_le_compat_r; exact Hneg).
      rewrite Rplus_0_l in Hle_aux_pre.
      assert (Hdiv_bound :
        tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) <=
        Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) by
        (unfold Rdiv; apply Rmult_le_compat_r;
         [ apply Rlt_le; apply Rinv_0_lt_compat; nra | exact Hsq ]).
      apply Rle_trans with (tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
      - exact Hle_aux_pre.
      - exact Hdiv_bound.
    }
    assert (Hratio_pos : 0 < sigmu / sigpi).
    {
      unfold Rdiv.
      apply Rmult_lt_0_compat; [ lra | apply Rinv_0_lt_compat; exact Hpi ].
    }
    apply Rmult_le_compat_l; [ apply Rlt_le; exact Hratio_pos | ].
    destruct (Rlt_le_dec
          (- (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2)
          (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) as [Hlt' | Hge].
    + left; apply exp_increasing; exact Hlt'.
    + assert (Heq :
          - (tau + sigmu * xi) ^ 2 / (2 * sigpi ^ 2) + xi ^ 2 / 2 =
          Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) by
          (apply Rle_antisym; [exact Hexp_le | exact Hge]).
      rewrite Heq.
      right; reflexivity.
  - intros rho Cbound Hrho.
    assert (Hdiff : 0 <= sumN Q (fun q => wq q * Cbound - wq q * rho q)).
    {
      apply sumN_nonneg_base; intros q Hq.
      specialize (Hwpos q Hq) as Hwq.
      specialize (Hrho q Hq) as Hrq.
      replace (wq q * Cbound - wq q * rho q) with (wq q * (Cbound - rho q)) by ring.
      apply Rmult_le_pos; [ exact Hwq | lra ].
    }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hwsum in Hdiff.
    replace (1 * Cbound) with Cbound in Hdiff by ring.
    lra.
Qed.
