From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0036_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq xi tau : nat -> R)
         (sig_pi sig_mu Btau : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (0 < sig_mu ^ 2 - sig_pi ^ 2) /\
    (forall q : nat,
      xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2) =
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2)
      + tau q ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall q : nat,
      xi q ^ 2 / 2 - (25 / 32) * (xi q + tau q) ^ 2 =
      - ((9 / 32) * (xi q + (25 / 9) * tau q) ^ 2)
      + (25 / 18) * tau q ^ 2) /\
    (forall q : nat, (q < Q)%nat ->
      (0 < (sig_mu / sig_pi) *
             exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) /\
       (sig_mu / sig_pi) *
             exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) <=
       (sig_mu / sig_pi) *
             exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))) /\
    (sumN Q (fun q : nat =>
       wq q *
        ((sig_mu / sig_pi) *
          exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2))))
     <=
     (sig_mu / sig_pi) *
       exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
Proof.
  intros Q wq xi tau sig_pi sig_mu Btau Hsigpi_pos Hsigpi_lt_sigmu
         HBtau_nonneg Hwq_nonneg Hwq_sum Htau_abs.
  assert (Hsigmu_pos : 0 < sig_mu) by lra.
  assert (Hsigpi_nz : sig_pi <> 0) by lra.
  assert (HDelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (HDelta_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by lra.

  assert (Hcomp_all : forall q : nat,
      xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2) =
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2)
      + tau q ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros q. field; repeat split; try assumption; try lra; try nra. }

  assert (Hcan_all : forall q : nat,
      xi q ^ 2 / 2 - (25 / 32) * (xi q + tau q) ^ 2 =
      - ((9 / 32) * (xi q + (25 / 9) * tau q) ^ 2)
      + (25 / 18) * tau q ^ 2).
  { intros q. field; repeat split; try assumption; try lra; try nra. }

  assert (Hbound : forall q : nat, (q < Q)%nat ->
      (0 < (sig_mu / sig_pi) *
             exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) /\
       (sig_mu / sig_pi) *
             exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) <=
       (sig_mu / sig_pi) *
             exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))).
  {
    intros q Hq.
    assert (Htau_q : Rabs (tau q) <= Btau) by (apply Htau_abs; exact Hq).
    assert (Hsq_tau : tau q ^ 2 <= Btau ^ 2) by
      (unfold Rabs in Htau_q; destruct (Rcase_abs (tau q)); nra).
    assert (Hdiv_tau :
      tau q ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) <=
      Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { unfold Rdiv.
      apply Rmult_le_compat_r.
      - left. apply Rinv_0_lt_compat. nra.
      - exact Hsq_tau.
    }
    assert (Hcomp_q := Hcomp_all q).
    set (earg := xi q ^ 2 / 2 -
       (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) in *.
    set (u := xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) in Hcomp_q.
    assert (Hcpos :
      0 < (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      - exact HDelta_pos.
      - apply Rinv_0_lt_compat. nra.
    }
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hprod_nonneg :
      0 <= ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) * u ^ 2).
    { apply Rmult_le_pos.
      - left. exact Hcpos.
      - exact Hu2.
    }
    assert (Hnonpos :
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) * u ^ 2) <= 0) by lra.
    assert (HE_le_B :
      earg <= Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
    { rewrite Hcomp_q. lra. }
    assert (Hexp_le :
      exp earg <= exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    { destruct (Rlt_le_dec earg
          (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) as [Hlt | Hge].
      - left. apply exp_increasing. exact Hlt.
      - assert (Heq : earg = Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) by lra.
        rewrite Heq. right. reflexivity.
    }
    assert (Hratio_pos : 0 < sig_mu / sig_pi).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      - exact Hsigmu_pos.
      - apply Rinv_0_lt_compat. exact Hsigpi_pos.
    }
    split.
    - apply Rmult_lt_0_compat.
      + exact Hratio_pos.
      + apply exp_pos.
    - apply Rmult_le_compat_l.
      + left. exact Hratio_pos.
      + exact Hexp_le.
  }

  assert (Hweighted :
    sumN Q (fun q : nat =>
      wq q *
        ((sig_mu / sig_pi) *
          exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2))))
    <=
    (sig_mu / sig_pi) *
      exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
  {
    assert (Hdiff :
      0 <= sumN Q (fun q : nat =>
        wq q *
          ((sig_mu / sig_pi) *
            exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
        -
        wq q *
          ((sig_mu / sig_pi) *
            exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2))))).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq_q : 0 <= wq q) by (apply Hwq_nonneg; exact Hq).
      assert (Hrho_le :
        (sig_mu / sig_pi) *
          exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2))
        <=
        (sig_mu / sig_pi) *
          exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
      { destruct (Hbound q Hq) as [_ Hle]. exact Hle. }
      assert (Hprod :
        wq q *
          ((sig_mu / sig_pi) *
            exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)))
        <=
        wq q *
          ((sig_mu / sig_pi) *
            exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))).
      { apply Rmult_le_compat_l.
        - exact Hwq_q.
        - exact Hrho_le.
      }
      lra.
    }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hwq_sum in Hdiff.
    lra.
  }

  repeat match goal with |- _ /\ _ => split end.
  - exact HDelta_pos.
  - exact Hcomp_all.
  - exact Hcan_all.
  - exact Hbound.
  - exact Hweighted.
Qed.
