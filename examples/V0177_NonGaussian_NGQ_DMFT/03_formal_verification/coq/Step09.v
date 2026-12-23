From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step09_v0177_general_log_rho_square :
  forall xi tau sig_pi sig_mu : R,
    0 < sig_pi ->
    sig_pi < sig_mu ->
    xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
    = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
      + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)).
Proof.
  intros xi tau sig_pi sig_mu Hsig_pi Hsig_mu.
  assert (Hpi2_pos : 0 < sig_pi ^ 2).
  { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
    apply Rmult_lt_0_compat; exact Hsig_pi. }
  assert (Hdm_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2).
  { replace (sig_mu ^ 2 - sig_pi ^ 2) with ((sig_mu - sig_pi) * (sig_mu + sig_pi)) by ring.
    apply Rmult_lt_0_compat; lra. }
  assert (H2pi2_pos : 0 < 2 * sig_pi ^ 2).
  { apply Rmult_lt_0_compat.
    - lra.
    - exact Hpi2_pos. }
  assert (H2dm_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2)).
  { apply Rmult_lt_0_compat.
    - lra.
    - exact Hdm_pos. }
  assert (H2_nz : 2 <> 0) by lra.
  assert (Hpi_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig_pi).
  assert (Hpi2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hpi2_pos).
  assert (H2pi2_nz : 2 * sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact H2pi2_pos).
  assert (Hdm_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hdm_pos).
  assert (H2dm_nz : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0) by (apply Rgt_not_eq; exact H2dm_pos).
  field; repeat split; assumption.
Qed.

Lemma step09_v0177_canonical_pole_identity :
  forall x t : R,
    x ^ 2 / 2 - (25 / 32) * (x + t) ^ 2
    = - ((9 / 32) * (x + (25 / 9) * t) ^ 2)
      + (25 / 18) * t ^ 2.
Proof.
  intros x t.
  field; repeat split; lra.
Qed.

Theorem v0177_ngq_step09_compact_measure_pole_elimination :
  forall (xi tau sig_pi sig_mu Btau : R)
         (Q : nat) (wq xi_n tau_n : nat -> R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau_n q) <= Btau) ->
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
       = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\
    (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
        = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
          + (25 / 18) * tau ^ 2)
    /\
    sumN Q (fun q =>
          wq q * ((5 / 4) * exp ((xi_n q) ^ 2 / 2
                    - (25 / 32) * (xi_n q + tau_n q) ^ 2)))
        <= (5 / 4) * exp ((25 / 18) * Btau ^ 2).
Proof.
  intros xi tau sig_pi sig_mu Btau Q wq xi_n tau_n
         Hsig_pi Hsig_mu Hsum Hw_nonneg Htau_bound.

  repeat match goal with |- _ /\ _ => split end.

  - exact (step09_v0177_general_log_rho_square xi tau sig_pi sig_mu Hsig_pi Hsig_mu).

  - exact (step09_v0177_canonical_pole_identity xi tau).

  - assert (Hpoint :
      forall q, (q < Q)%nat ->
        (5 / 4) * exp ((xi_n q) ^ 2 / 2
            - (25 / 32) * (xi_n q + tau_n q) ^ 2)
        <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)).
    {
      intros q Hq.
      specialize (Htau_bound q Hq) as Htauq.

      assert (Hsq : (tau_n q) ^ 2 <= Btau ^ 2).
      { unfold Rabs in Htauq. destruct (Rcase_abs (tau_n q)); nra. }

      pose proof (step09_v0177_canonical_pole_identity (xi_n q) (tau_n q)) as Hcanon_q.

      set (u := xi_n q + 25 / 9 * tau_n q).
      assert (HsqU : 0 <= u ^ 2).
      { replace (u ^ 2) with (u * u) by ring; apply Rle_0_sqr. }

      assert (H9_32_nonneg : 0 <= 9 / 32).
      { unfold Rdiv; apply Rmult_le_pos.
        - lra.
        - left; apply Rinv_0_lt_compat; lra. }
      assert (Hterm9_nonneg : 0 <= (9 / 32) * u ^ 2).
      { apply Rmult_le_pos; [exact H9_32_nonneg | exact HsqU]. }
      assert (Hneg_le : - ((9 / 32) * u ^ 2) <= 0) by lra.

      assert (H25_18_pos : 0 < 25 / 18).
      { unfold Rdiv; apply Rmult_lt_0_compat.
        - lra.
        - apply Rinv_0_lt_compat; lra. }
      assert (Hterm25 : (25 / 18) * (tau_n q) ^ 2 <= (25 / 18) * Btau ^ 2).
      { apply Rmult_le_compat_l; [left; exact H25_18_pos | exact Hsq]. }

      assert (Hsum_le :
        - ((9 / 32) * u ^ 2) + (25 / 18) * (tau_n q) ^ 2
        <= 0 + (25 / 18) * Btau ^ 2).
      { apply Rplus_le_compat; [exact Hneg_le | exact Hterm25]. }
      rewrite Rplus_0_l in Hsum_le.
      unfold u in Hsum_le.

      assert (Hexp_le_arg :
        (xi_n q) ^ 2 / 2 - (25 / 32) * (xi_n q + tau_n q) ^ 2
        <= (25 / 18) * Btau ^ 2).
      { rewrite Hcanon_q.
        exact Hsum_le. }

      assert (Hexp_mono :
        exp ((xi_n q) ^ 2 / 2 - (25 / 32) * (xi_n q + tau_n q) ^ 2)
        <= exp ((25 / 18) * Btau ^ 2)).
      {
        destruct (Rlt_le_dec
          ((xi_n q) ^ 2 / 2 - (25 / 32) * (xi_n q + tau_n q) ^ 2)
          ((25 / 18) * Btau ^ 2)) as [Hlt | Hge].
        - left; apply exp_increasing; exact Hlt.
        - assert (Heq :
            (xi_n q) ^ 2 / 2 - (25 / 32) * (xi_n q + tau_n q) ^ 2
              = (25 / 18) * Btau ^ 2).
          { apply Rle_antisym; [exact Hexp_le_arg | exact Hge]. }
          rewrite Heq; right; reflexivity.
      }

      assert (H5_4_pos : 0 < 5 / 4).
      { unfold Rdiv; apply Rmult_lt_0_compat.
        - lra.
        - apply Rinv_0_lt_compat; lra. }

      apply Rmult_le_compat_l; [left; exact H5_4_pos | exact Hexp_mono].
    }

    assert (Hdiff :
      0 <= sumN Q (fun q =>
        wq q * ((5 / 4) * exp ((25 / 18) * Btau ^ 2))
        - wq q * ((5 / 4) * exp ((xi_n q) ^ 2 / 2
                    - (25 / 32) * (xi_n q + tau_n q) ^ 2)))).
    {
      apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq : 0 <= wq q) by (apply Hw_nonneg; exact Hq).
      assert (Hrhoq :
        (5 / 4) * exp ((xi_n q) ^ 2 / 2 - (25 / 32) * (xi_n q + tau_n q) ^ 2)
        <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)) by (apply Hpoint; exact Hq).
      set (a := wq q * ((5 / 4) * exp ((xi_n q) ^ 2 / 2 - (25 / 32) * (xi_n q + tau_n q) ^ 2))).
      set (b := wq q * ((5 / 4) * exp ((25 / 18) * Btau ^ 2))).
      assert (Hprod : a <= b).
      { unfold a, b; apply Rmult_le_compat_l; [exact Hwq | exact Hrhoq]. }
      assert (Hle_shift : a + - a <= b + - a).
      { exact (Rplus_le_compat_r (- a) a b Hprod). }
      assert (Ha_ann : a + - a = 0) by ring.
      rewrite Ha_ann in Hle_shift.
      unfold Rminus; exact Hle_shift.
    }

    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
