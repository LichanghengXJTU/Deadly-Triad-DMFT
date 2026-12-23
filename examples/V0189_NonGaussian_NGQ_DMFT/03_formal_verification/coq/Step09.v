From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0189_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (sigpi sigmu Btau : R),
    sumN Q wq = 1 ->
    0 < sigpi ->
    sigpi < sigmu ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    ((forall (t x : R),
        x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
        - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2) /\
     (forall (t x sp sm : R), 0 < sp -> sp < sm ->
        x ^ 2 / 2 - (t + sm * x) ^ 2 / (2 * sp ^ 2) =
        - ((sm ^ 2 - sp ^ 2) / (2 * sp ^ 2)) *
            (x + (sm / (sm ^ 2 - sp ^ 2)) * t) ^ 2
        + t ^ 2 / (2 * (sm ^ 2 - sp ^ 2))) /\
     (forall q : nat, (q < Q)%nat ->
        (sigmu / sigpi) *
          exp (xi q ^ 2 / 2 -
               (tau q + sigmu * xi q) ^ 2 / (2 * sigpi ^ 2))
        <=
        (sigmu / sigpi) *
          exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))) /\
     (sumN Q (fun q : nat =>
                wq q *
                  ((sigmu / sigpi) *
                    exp (xi q ^ 2 / 2 -
                         (tau q + sigmu * xi q) ^ 2 / (2 * sigpi ^ 2))))
      <=
      (sigmu / sigpi) *
        exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))))).
Proof.
  intros Q wq tau xi sigpi sigmu Btau Hsum Hsp Hlt HBnonneg Hw_nonneg Htau_abs.
  assert (Hcanon : forall t x : R,
      x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
      - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2).
  { intros t x. field; lra. }
  assert (Hcomp : forall (t x sp sm : R), 0 < sp -> sp < sm ->
      x ^ 2 / 2 - (t + sm * x) ^ 2 / (2 * sp ^ 2) =
      - ((sm ^ 2 - sp ^ 2) / (2 * sp ^ 2)) *
          (x + (sm / (sm ^ 2 - sp ^ 2)) * t) ^ 2
      + t ^ 2 / (2 * (sm ^ 2 - sp ^ 2))).
  { intros t x sp sm Hsp0 Hlt0.
    assert (Hdpos : 0 < sm ^ 2 - sp ^ 2) by nra.
    field; repeat split; try lra; try nra. }
  assert (Hratio_pos : 0 < sigmu / sigpi).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. lra. }
  assert (Hpoint : forall q : nat, (q < Q)%nat ->
      (sigmu / sigpi) *
        exp (xi q ^ 2 / 2 -
             (tau q + sigmu * xi q) ^ 2 / (2 * sigpi ^ 2))
      <=
      (sigmu / sigpi) *
        exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
  { intros q Hq.
    assert (Habs : Rabs (tau q) <= Btau) by (apply Htau_abs; exact Hq).
    set (A := xi q ^ 2 / 2 -
                (tau q + sigmu * xi q) ^ 2 / (2 * sigpi ^ 2)).
    set (B := Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
    assert (HDpos : 0 < sigmu ^ 2 - sigpi ^ 2) by nra.
    assert (Hsq : (tau q) ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Habs; destruct (Rcase_abs (tau q)); nra).
    assert (HAle : A <= B).
    { unfold A, B.
      rewrite (Hcomp (tau q) (xi q) sigpi sigmu Hsp Hlt).
      set (u := xi q + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * tau q).
      assert (Hu2 : 0 <= u ^ 2) by nra.
      assert (Hcoef : 0 <= (sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)).
      { unfold Rdiv.
        left. apply Rmult_lt_0_compat.
        - exact HDpos.
        - apply Rinv_0_lt_compat. nra. }
      assert (Hprod : 0 <= ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2)
        by (apply Rmult_le_pos; assumption).
      assert (Hneg :
          - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2) <= 0) by lra.
      replace (- ((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2)
        with (- (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) * u ^ 2)) by ring.
      assert (Htau_div :
          tau q ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))
          <= Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2))).
      { unfold Rdiv.
        apply Rmult_le_compat_r.
        - left. apply Rinv_0_lt_compat. nra.
        - exact Hsq. }
      lra. }
    assert (Hexp_le : exp A <= exp B).
    { destruct (Rlt_le_dec A B) as [HltAB | HgeAB].
      - left. apply exp_increasing. exact HltAB.
      - assert (Heq : A = B) by lra.
        rewrite Heq. right. reflexivity. }
    apply Rmult_le_compat_l.
    - left. exact Hratio_pos.
    - exact Hexp_le. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hcanon.
  - exact Hcomp.
  - exact Hpoint.
  - pose (rho_fun := fun q : nat =>
        (sigmu / sigpi) *
          exp (xi q ^ 2 / 2 -
               (tau q + sigmu * xi q) ^ 2 / (2 * sigpi ^ 2))).
    pose (rho_max := (sigmu / sigpi) *
        exp (Btau ^ 2 / (2 * (sigmu ^ 2 - sigpi ^ 2)))).
    change (sumN Q (fun q : nat => wq q * rho_fun q) <= rho_max).
    assert (Hdiff :
        0 <= sumN Q (fun q : nat =>
               wq q * rho_max - wq q * rho_fun q)).
    { apply sumN_nonneg_base. intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hw_nonneg; exact Hq).
      assert (Hbound : rho_fun q <= rho_max).
      { unfold rho_fun, rho_max. apply Hpoint. exact Hq. }
      replace (wq q * rho_max - wq q * rho_fun q)
        with (wq q * (rho_max - rho_fun q)) by ring.
      apply Rmult_le_pos; [exact Hwq | lra]. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
