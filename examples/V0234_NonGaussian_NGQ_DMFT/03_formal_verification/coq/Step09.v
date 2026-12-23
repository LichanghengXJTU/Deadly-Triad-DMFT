From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_rho (tau xi : R) : R :=
  (5 / 4) * exp ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2).

Definition Step09_rho_bound (Btau : R) : R :=
  (5 / 4) * exp ((25 / 18) * Btau ^ 2).

Lemma Step09_sq_le : forall x B : R, 0 <= B -> Rabs x <= B -> x ^ 2 <= B ^ 2.
Proof.
  intros x B HB H.
  destruct (Rlt_le_dec x 0) as [Hx | Hx].
  - assert (Habsx : Rabs x = - x) by (apply Rabs_left; lra).
    rewrite Habsx in H.
    replace (x ^ 2) with ((- x) * (- x)) by ring.
    replace (B ^ 2) with (B * B) by ring.
    apply (Rmult_le_compat (- x) B (- x) B); lra.
  - assert (Habsx : Rabs x = x) by (apply Rabs_right; lra).
    rewrite Habsx in H.
    replace (x ^ 2) with (x * x) by ring.
    replace (B ^ 2) with (B * B) by ring.
    apply (Rmult_le_compat x B x B); lra.
Qed.

Lemma Step09_general_completion :
  forall (sigpi sigmu tau xi : R),
    sigpi > 0 ->
    sigmu > sigpi ->
    (- ((tau + sigmu * xi)^2)) / (2 * sigpi^2) + xi^2 / 2 =
    (- (((sigmu^2 - sigpi^2) / (2 * sigpi^2))) *
       (xi + (sigmu / (sigmu^2 - sigpi^2)) * tau)^2
     + tau^2 / (2 * (sigmu^2 - sigpi^2))).
Proof.
  intros sigpi sigmu tau xi Hsp Hsm.
  field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.

Lemma Step09_canonical_completion :
  forall (tau xi : R),
    ((1 / 2) * xi^2 - (25 / 32) * (xi + tau)^2)
    =
    ((- (9 / 32)) * (xi + (25 / 9) * tau)^2
     + (25 / 18) * tau^2).
Proof.
  intros tau xi.
  field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.

Theorem v0234_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau sigpi sigmu : R),
    sigpi > 0 ->
    sigmu > sigpi ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (tau0 xi0 : R),
      (- ((tau0 + sigmu * xi0)^2)) / (2 * sigpi^2) + xi0^2 / 2 =
      (- (((sigmu^2 - sigpi^2) / (2 * sigpi^2))) *
         (xi0 + (sigmu / (sigmu^2 - sigpi^2)) * tau0)^2
       + tau0^2 / (2 * (sigmu^2 - sigpi^2)))) /\
    (forall (tau0 xi0 : R),
      (1 / 2) * xi0^2 - (25 / 32) * (xi0 + tau0)^2 =
      (- (9 / 32)) * (xi0 + (25 / 9) * tau0)^2 + (25 / 18) * tau0^2) /\
    sumN Q (fun q : nat => wq q * Step09_rho (tau q) (xi q))
      <= Step09_rho_bound Btau.
Proof.
  intros Q wq tau xi Btau sigpi sigmu Hsp Hsm Hsum Hnonneg Htau.
  repeat match goal with |- _ /\ _ => split end.
  - intros tau0 xi0.
    exact (Step09_general_completion sigpi sigmu tau0 xi0 Hsp Hsm).
  - intros tau0 xi0.
    exact (Step09_canonical_completion tau0 xi0).
  - assert (Hrho : forall q : nat, (q < Q)%nat ->
        Step09_rho (tau q) (xi q) <= Step09_rho_bound Btau).
    {
      intros q Hq.
      pose proof (Htau q Hq) as Htabs.
      assert (HB0 : 0 <= Btau) by
        (apply Rle_trans with (Rabs (tau q));
         [apply Rabs_pos | exact Htabs]).
      assert (Hsq : (tau q)^2 <= Btau^2) by
        (apply (Step09_sq_le (tau q) Btau HB0 Htabs)).
      unfold Step09_rho, Step09_rho_bound.
      assert (HEle :
        (1 / 2) * (xi q)^2 - (25 / 32) * (xi q + tau q)^2
        <= (25 / 18) * Btau^2).
      {
        rewrite (Step09_canonical_completion (tau q) (xi q)).
        set (u := xi q + (25 / 9) * tau q).
        assert (Hu2 : 0 <= u^2) by nra.
        assert (Hc : 0 <= 25 / 18) by
          (unfold Rdiv; apply Rmult_le_pos;
           [lra | left; apply Rinv_0_lt_compat; lra]).
        assert (Hpos : (25 / 18) * (tau q)^2 <= (25 / 18) * Btau^2).
        { apply Rmult_le_compat_l; [exact Hc | exact Hsq]. }
        assert (H9_32 : 0 <= 9 / 32) by
          (unfold Rdiv; apply Rmult_le_pos;
           [lra | left; apply Rinv_0_lt_compat; lra]).
        assert (Hnegc : - (9 / 32) <= 0) by lra.
        assert (Hneg : - (9 / 32) * u^2 <= 0).
        {
          assert (Hprod : - (9 / 32) * u^2 <= 0 * u^2).
          { apply Rmult_le_compat_r; [exact Hu2 | exact Hnegc]. }
          rewrite Rmult_0_l in Hprod.
          exact Hprod.
        }
        assert (Hle1 : - (9 / 32) * u^2 + (25 / 18) * (tau q)^2
                         <= (25 / 18) * (tau q)^2).
        {
          assert (Htmp : - (9 / 32) * u^2 + (25 / 18) * (tau q)^2
                         <= 0 + (25 / 18) * (tau q)^2).
          { apply Rplus_le_compat_r; exact Hneg. }
          rewrite Rplus_0_l in Htmp.
          exact Htmp.
        }
        apply Rle_trans with ((25 / 18) * (tau q)^2).
        + exact Hle1.
        + exact Hpos.
      }
      assert (Hexp_le :
        exp ((1 / 2) * (xi q)^2 - (25 / 32) * (xi q + tau q)^2)
        <= exp ((25 / 18) * Btau^2)).
      {
        destruct (Rlt_le_dec
              ((1 / 2) * (xi q)^2 - (25 / 32) * (xi q + tau q)^2)
              ((25 / 18) * Btau^2)) as [Hlt | Hge].
        - apply Rlt_le; apply exp_increasing; exact Hlt.
        - assert (Heq :
              (1 / 2) * (xi q)^2 - (25 / 32) * (xi q + tau q)^2
              = (25 / 18) * Btau^2).
          { apply Rle_antisym; [exact HEle | exact Hge]. }
          rewrite Heq.
          apply Rle_refl.
      }
      assert (H54 : 0 <= 5 / 4) by
        (unfold Rdiv; apply Rmult_le_pos;
         [lra | left; apply Rinv_0_lt_compat; lra]).
      apply Rmult_le_compat_l; [exact H54 | exact Hexp_le].
    }
    assert (Hdiff : 0 <= sumN Q
      (fun q : nat => wq q * Step09_rho_bound Btau
                - wq q * Step09_rho (tau q) (xi q))).
    {
      apply sumN_nonneg_base. intros q Hq.
      pose proof (Hnonneg q Hq) as Hwq.
      pose proof (Hrho q Hq) as Hrq.
      set (C := Step09_rho_bound Btau) in *.
      set (rhq := Step09_rho (tau q) (xi q)) in *.
      assert (HdifC : 0 <= C - rhq) by lra.
      replace (wq q * C - wq q * rhq) with (wq q * (C - rhq)) by ring.
      apply Rmult_le_pos; [exact Hwq | exact HdifC].
    }
    rewrite sumN_minus in Hdiff.
    rewrite (sumN_scale_r Q (Step09_rho_bound Btau) wq) in Hdiff.
    rewrite Hsum in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
