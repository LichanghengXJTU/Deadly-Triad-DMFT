From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0257_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq rho : nat -> R)
         (tau xi sigmu sigpi Btau C : R),
    0 < sigpi ->
    sigpi < sigmu ->
    0 <= Btau ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> rho q <= C) ->
    ( - ((tau + sigmu * xi) ^ 2) / (2 * sigpi ^ 2) + xi ^ 2 / 2
      = - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
            (xi + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) )
    /\ ( (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
       = - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
         + (25 / 18) * tau ^ 2 )
    /\ (forall tau_n xi_n : R,
          Rabs tau_n <= Btau ->
          - ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2) + xi_n ^ 2 / 2
          <= tau_n ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)) )
    /\ (forall tau_n xi_n : R,
          Rabs tau_n <= Btau ->
          (sigmu / sigpi) *
             exp (- ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2)
                  + xi_n ^ 2 / 2)
          <= (sigmu / sigpi) *
             exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) )
    /\ sumN Q (fun q => wq q * rho q) <= C.
Proof.
  intros Q wq rho tau xi sigmu sigpi Btau C Hpi Hlt HBtau Hsum Hwq Hrho.
  repeat match goal with |- _ /\ _ => split end.
  - field; repeat split; try nra; try lra; try ring.
  - field; repeat split; try nra; try lra; try ring.
  - intros tau_n xi_n Habs.
    assert (HDpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    assert (Hgen :
      - ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2) + xi_n ^ 2 / 2
      = - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
            (xi_n + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau_n) ^ 2
        + tau_n ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
      by (field; repeat split; try nra; try lra; try ring).
    rewrite Hgen.
    set (u := xi_n + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau_n).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Ha : 0 <= (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
    { unfold Rdiv. apply Rmult_le_pos.
      - lra.
      - left. apply Rinv_0_lt_compat. nra. }
    assert (Hterm : 0 <= ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2)
      by (apply Rmult_le_pos; [exact Ha | exact Hu2]).
    lra.
  - intros tau_n xi_n Habs.
    assert (Hsqtau : tau_n ^ 2 <= Btau ^ 2).
    { unfold Rabs in Habs. destruct (Rcase_abs tau_n); nra. }
    assert (HDpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    assert (Hgen :
      - ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2) + xi_n ^ 2 / 2
      = - ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
            (xi_n + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau_n) ^ 2
        + tau_n ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))
      by (field; repeat split; try nra; try lra; try ring).
    assert (Hanchor :
      - ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2) + xi_n ^ 2 / 2
      <= tau_n ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { rewrite Hgen.
      set (u := xi_n + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau_n).
      assert (Hu2 : 0 <= u ^ 2) by nra.
      assert (Ha : 0 <= (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
      { unfold Rdiv. apply Rmult_le_pos.
        - lra.
        - left. apply Rinv_0_lt_compat. nra. }
      assert (Hterm : 0 <= ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2)
        by (apply Rmult_le_pos; [exact Ha | exact Hu2]).
      lra. }
    assert (Hquot :
      tau_n ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
      <= Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. nra.
      - exact Hsqtau. }
    assert (Hlog :
      - ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2) + xi_n ^ 2 / 2
      <= Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) by lra.
    assert (Hexp :
      exp (- ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2)
           + xi_n ^ 2 / 2)
      <= exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
    { destruct (Rlt_le_dec
                  (- ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2)
                   + xi_n ^ 2 / 2)
                  (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))))
        as [Hlt' | Hge].
      - left. apply exp_increasing. exact Hlt'.
      - assert (Heq :
          - ((tau_n + sigmu * xi_n) ^ 2) / (2 * sigpi ^ 2) + xi_n ^ 2 / 2
          = Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))) by lra.
        rewrite Heq. right. reflexivity. }
    assert (Hratio_pos : 0 < sigmu / sigpi).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      - lra.
      - apply Rinv_0_lt_compat. lra. }
    apply Rmult_le_compat_l.
    + left. exact Hratio_pos.
    + exact Hexp.
  - assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * rho q)).
    { apply sumN_nonneg_base. intros q Hq.
      specialize (Hwq q Hq). specialize (Hrho q Hq).
      replace (wq q * C - wq q * rho q)
        with (wq q * (C - rho q)) by ring.
      apply Rmult_le_pos.
      - exact Hwq.
      - lra. }
    rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
    lra.
Qed.
