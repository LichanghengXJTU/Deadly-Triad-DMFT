From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step09_Rdiv_pos : forall a b : R, 0 < a -> 0 < b -> 0 < a / b.
Proof.
  intros a b Ha Hb.
  unfold Rdiv.
  apply Rmult_lt_0_compat.
  - exact Ha.
  - apply Rinv_0_lt_compat.
    exact Hb.
Qed.

Definition step09_logrho (tau xi : R) : R :=
  - (25 / 32) * (xi + tau) ^ 2 + xi ^ 2 / 2.

Definition step09_rho (tau xi : R) : R :=
  (5 / 4) * exp (step09_logrho tau xi).

Definition step09_bound (Btau : R) : R :=
  (5 / 4) * exp ((25 / 18) * Btau ^ 2).

Theorem v0059_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall t x : R,
       x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2 =
       - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2) /\
    (forall t x : R,
       step09_logrho t x =
       - (9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2) /\
    (forall t x : R, 0 < step09_rho t x) /\
    sumN Q (fun q : nat => wq q * step09_rho (tau q) (xi q)) <=
      step09_bound Btau.
Proof.
  intros Q wq tau xi Btau Hw Hw_nonneg HB Htau.
  repeat match goal with |- _ /\ _ => split end.
  - intros t x.
    field; try lra; try nra;
      try (apply Rgt_not_eq; apply step09_Rdiv_pos; lra).
  - intros t x.
    unfold step09_logrho.
    field; try lra; try nra;
      try (apply Rgt_not_eq; apply step09_Rdiv_pos; lra).
  - intros t x.
    unfold step09_rho.
    apply Rmult_lt_0_compat.
    + apply step09_Rdiv_pos; lra.
    + apply exp_pos.
  - assert (H_rho_le : forall q : nat, (q < Q)%nat ->
        step09_rho (tau q) (xi q) <= step09_bound Btau).
    {
      intros q Hq.
      unfold step09_rho, step09_logrho, step09_bound.
      assert (Hid : - (25 / 32) * (xi q + tau q) ^ 2 + xi q ^ 2 / 2 =
                    - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
                    + (25 / 18) * tau q ^ 2).
      { field; try lra; try nra;
          try (apply Rgt_not_eq; apply step09_Rdiv_pos; lra). }
      rewrite Hid.
      assert (Habs := Htau q Hq).
      assert (Hsq : tau q ^ 2 <= Btau ^ 2)
        by (unfold Rabs in Habs; destruct (Rcase_abs (tau q)); nra).
      set (y := xi q + (25 / 9) * tau q) in *.
      set (c := 9 / 32) in *.
      set (d := 25 / 18) in *.
      assert (Hc : 0 <= c).
      { left. unfold c. apply step09_Rdiv_pos; lra. }
      assert (Hdpos : 0 < d).
      { unfold d. apply step09_Rdiv_pos; lra. }
      assert (Hy2 : 0 <= y ^ 2) by (simpl; nra).
      assert (Hcy : 0 <= c * y ^ 2).
      { apply Rmult_le_pos; assumption. }
      assert (Hneg : - c * y ^ 2 <= 0).
      { assert (Heq : - c * y ^ 2 = - (c * y ^ 2)) by ring.
        rewrite Heq. lra. }
      assert (Htau2 : d * tau q ^ 2 <= d * Btau ^ 2).
      { apply Rmult_le_compat_l.
        - left. exact Hdpos.
        - exact Hsq. }
      assert (Harg_le : - c * y ^ 2 + d * tau q ^ 2 <= d * Btau ^ 2).
      { apply Rle_trans with (0 + d * tau q ^ 2).
        - apply Rplus_le_compat; [exact Hneg | apply Rle_refl].
        - rewrite Rplus_0_l; exact Htau2. }
      assert (Hexp_le :
        exp (- c * y ^ 2 + d * tau q ^ 2) <= exp (d * Btau ^ 2)).
      { destruct (Rlt_le_dec (- c * y ^ 2 + d * tau q ^ 2)
                              (d * Btau ^ 2)) as [Hlt | Hnotlt].
        - left. apply exp_increasing. exact Hlt.
        - assert (Heq : - c * y ^ 2 + d * tau q ^ 2 = d * Btau ^ 2) by lra.
          rewrite Heq. right. reflexivity. }
      apply Rmult_le_compat_l.
      + left. apply step09_Rdiv_pos; lra.
      + exact Hexp_le.
    }
    assert (Hdiff : 0 <= sumN Q (fun q : nat =>
        wq q * step09_bound Btau - wq q * step09_rho (tau q) (xi q))).
    {
      apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hw_nonneg q Hq).
      specialize (H_rho_le q Hq).
      assert (Hfactor : wq q * step09_bound Btau
                      - wq q * step09_rho (tau q) (xi q) =
                        wq q * (step09_bound Btau - step09_rho (tau q) (xi q)))
        by ring.
      rewrite Hfactor.
      apply Rmult_le_pos; [exact Hw_nonneg | lra].
    }
    rewrite sumN_minus in Hdiff.
    rewrite (sumN_scale_r Q (step09_bound Btau) wq) in Hdiff.
    rewrite Hw in Hdiff.
    lra.
Qed.
