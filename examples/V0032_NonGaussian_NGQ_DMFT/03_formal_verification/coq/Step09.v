From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0032_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R) (sig_pi sig_mu Btau : R)
         (tau xi rho : nat -> R),
    (forall i, (i < Q)%nat -> 0 <= wq i) ->
    sumN Q wq = 1 ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    (forall i, (i < Q)%nat ->
       Rabs (tau i) <= Btau /\
       rho i = sig_mu / sig_pi *
         exp (- (tau i + sig_mu * xi i) ^ 2 / (2 * sig_pi ^ 2) + xi i ^ 2 / 2)) ->
    (forall t x : R,
       sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
       - (t + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2) + x ^ 2 / 2 =
       - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (x + sig_mu / (sig_mu ^ 2 - sig_pi ^ 2) * t) ^ 2) +
         t ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall u v : R,
       (1 / 2) * u ^ 2 - (25 / 32) * (u + v) ^ 2 =
       - ((9 / 32) * (u + 25 / 9 * v) ^ 2) + (25 / 18) * v ^ 2) /\
    sumN Q (fun i => wq i * rho i) <=
      sig_mu / sig_pi *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
Proof.
  intros Q wq sig_pi sig_mu Btau tau xi rho Hw Hsum Hsigpi Hsigm HB HBd.
  assert (Hdelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  assert (Hdelta_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by nra.
  assert (Hident : forall t x : R,
       sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
       - (t + sig_mu * x) ^ 2 / (2 * sig_pi ^ 2) + x ^ 2 / 2 =
       - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (x + sig_mu / (sig_mu ^ 2 - sig_pi ^ 2) * t) ^ 2) +
         t ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros t x Hd.
    field; repeat split; try lra; try nra; try assumption. }
  assert (Hcanon : forall u v : R,
       (1 / 2) * u ^ 2 - (25 / 32) * (u + v) ^ 2 =
       - ((9 / 32) * (u + 25 / 9 * v) ^ 2) + (25 / 18) * v ^ 2).
  { intros u v. field; repeat split; try lra; try nra. }
  repeat split.
  - intros t x Hd. exact (Hident t x Hd).
  - intros u v. exact (Hcanon u v).
  - set (rho_max := sig_mu / sig_pi *
           exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    assert (Hratio_pos : 0 < sig_mu / sig_pi).
    { unfold Rdiv.
      apply Rmult_lt_0_compat.
      - nra.
      - apply Rinv_0_lt_compat; nra. }
    assert (Hpoint : forall i, (i < Q)%nat -> rho i <= rho_max).
    { intros i Hi.
      destruct (HBd i Hi) as [Hsupp Hrho].
      rewrite Hrho.
      unfold rho_max.
      apply Rmult_le_compat_l.
      - apply Rlt_le; exact Hratio_pos.
      - rewrite (Hident (tau i) (xi i) Hdelta_nz).
        set (u := xi i + sig_mu / (sig_mu ^ 2 - sig_pi ^ 2) * tau i).
        set (c := (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)).
        set (tsd := tau i ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
        set (bsd := Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
        set (exponent := - (c * u ^ 2) + tsd).
        assert (Hu2 : 0 <= u ^ 2) by nra.
        assert (Hc_pos : 0 < c).
        { unfold c, Rdiv.
          apply Rmult_lt_0_compat.
          - exact Hdelta_pos.
          - apply Rinv_0_lt_compat; nra. }
        assert (Hku : 0 <= c * u ^ 2).
        { apply Rmult_le_pos.
          - apply Rlt_le; exact Hc_pos.
          - exact Hu2. }
        assert (Hneg : - (c * u ^ 2) <= 0) by nra.
        assert (Hsq : tau i ^ 2 <= Btau ^ 2).
        { unfold Rabs in Hsupp.
          destruct (Rcase_abs (tau i)); nra. }
        assert (Hdiv : tsd <= bsd).
        { unfold tsd, bsd, Rdiv.
          apply Rmult_le_compat_r.
          - apply Rlt_le; apply Rinv_0_lt_compat; nra.
          - exact Hsq. }
        assert (Hle1 : exponent <= tsd).
        { unfold exponent; nra. }
        assert (Hle2 : exponent <= bsd).
        { exact (Rle_trans _ _ _ Hle1 Hdiv). }
        destruct (Rlt_le_dec exponent bsd) as [Hlt | Hge].
        + apply Rlt_le; apply exp_increasing; exact Hlt.
        + assert (Heq : exponent = bsd) by (apply Rle_antisym; [exact Hle2 | exact Hge]).
          rewrite Heq; apply Rle_refl. }
    assert (Hdiff_nonneg :
      0 <= sumN Q (fun i => wq i * rho_max - wq i * rho i)).
    { apply sumN_nonneg_base.
      intros i Hi.
      pose proof (Hpoint i Hi) as Hri.
      pose proof (Hw i Hi) as Hwi.
      assert (Hle_prod : wq i * rho i <= wq i * rho_max).
      { apply Rmult_le_compat_l; [exact Hwi | exact Hri]. }
      nra. }
    rewrite sumN_minus in Hdiff_nonneg.
    rewrite sumN_scale_r in Hdiff_nonneg.
    rewrite Hsum in Hdiff_nonneg.
    rewrite Rmult_1_l in Hdiff_nonneg.
    lra.
Qed.
