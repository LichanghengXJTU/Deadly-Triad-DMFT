From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0040_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau xi : nat -> R)
         (sig_mu sig_pi B_tau : R),
    0 < sig_mu ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= B_tau) ->
    (0 < sig_mu ^ 2 - sig_pi ^ 2) /\
    (forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi)
       - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
       + (xi q) ^ 2 / 2
       =
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall (t x : R),
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2
       = -(9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2) /\
    (forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
       <= ln (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall q, (q < Q)%nat ->
       exp (ln (sig_mu / sig_pi)
            - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
            + (xi q) ^ 2 / 2)
       <= (sig_mu / sig_pi) *
          exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) /\
    sumN Q (fun q : nat =>
       wq q *
       exp (ln (sig_mu / sig_pi)
            - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
            + (xi q) ^ 2 / 2))
    <= (sig_mu / sig_pi) *
       exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
Proof.
  intros Q wq tau xi sig_mu sig_pi B_tau Hmu Hpi Hlt
         Hwq_nonneg Hsum Htau.

  assert (HD : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.

  assert (Hratio_pos : 0 < sig_mu / sig_pi).
  { unfold Rdiv.
    apply Rmult_lt_0_compat.
    - exact Hmu.
    - apply Rinv_0_lt_compat; lra. }

  assert (Hgen : forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi)
       - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
       + (xi q) ^ 2 / 2
       =
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros q Hq.
    field; repeat split; try lra; try nra; try (intro H; nra). }

  assert (Hcanon : forall (t x : R),
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2
       = -(9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2).
  { intros t x.
    field; repeat split; try lra; try nra; try (intro H; nra). }

  assert (Hsup : forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
       <= ln (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { intros q Hq.
    set (D := sig_mu ^ 2 - sig_pi ^ 2).
    set (u := xi q + (sig_mu / D) * tau q).
    set (c := D / (2 * sig_pi ^ 2)).
    set (e := (tau q) ^ 2 / (2 * D)).
    set (f := B_tau ^ 2 / (2 * D)).
    assert (HD' : 0 < D) by (unfold D; exact HD).
    assert (Htauq : Rabs (tau q) <= B_tau) by (apply Htau; exact Hq).
    assert (Hsq : (tau q) ^ 2 <= B_tau ^ 2).
    { unfold Rabs in Htauq.
      destruct (Rcase_abs (tau q)); nra. }
    assert (Hc : 0 <= c).
    { unfold c, Rdiv.
      left.
      apply Rmult_lt_0_compat.
      - exact HD'.
      - apply Rinv_0_lt_compat; nra. }
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hcu : 0 <= c * u ^ 2).
    { apply Rmult_le_pos; assumption. }
    assert (Hdiv : e <= f).
    { unfold e, f, Rdiv.
      apply Rmult_le_compat_r.
      - left; apply Rinv_0_lt_compat; lra.
      - exact Hsq. }
    lra. }

  assert (Hexp : forall q, (q < Q)%nat ->
       exp (ln (sig_mu / sig_pi)
            - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
            + (xi q) ^ 2 / 2)
       <= (sig_mu / sig_pi) *
          exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
  { intros q Hq.
    rewrite (Hgen q Hq).
    assert (Hle :
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
       <= ln (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
      by exact (Hsup q Hq).
    assert (Hexp_le :
       exp (ln (sig_mu / sig_pi)
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
            + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
       <= exp (ln (sig_mu / sig_pi)
               + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    { destruct (Rlt_le_dec
         (ln (sig_mu / sig_pi)
          - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
          + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
         (ln (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) as [Hltx | Hgex].
      - left; apply exp_increasing; exact Hltx.
      - assert (Heq :
           ln (sig_mu / sig_pi)
           - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
           + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
           = ln (sig_mu / sig_pi)
             + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
           by (apply Rle_antisym; [exact Hle | exact Hgex]).
        rewrite Heq; right; reflexivity. }
    transitivity (exp (ln (sig_mu / sig_pi)
                       + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    - exact Hexp_le.
    - rewrite exp_plus.
      rewrite exp_ln by exact Hratio_pos.
      apply Rle_refl. }

  assert (Hweighted :
       sumN Q (fun q : nat =>
         wq q *
         exp (ln (sig_mu / sig_pi)
              - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
              + (xi q) ^ 2 / 2))
       <= (sig_mu / sig_pi) *
          exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
  { set (F := fun q : nat =>
      exp (ln (sig_mu / sig_pi)
           - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
           + (xi q) ^ 2 / 2)).
    set (C0 := (sig_mu / sig_pi) *
      exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))).
    change (sumN Q (fun q : nat => wq q * F q) <= C0).
    assert (HFbound : forall q, (q < Q)%nat -> F q <= C0).
    { intros q Hq. unfold F, C0. exact (Hexp q Hq). }
    assert (Hdiff : 0 <= sumN Q (fun q : nat => wq q * C0 - wq q * F q)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hw : 0 <= wq q) by (apply Hwq_nonneg; exact Hq).
      assert (HF : F q <= C0) by (apply HFbound; exact Hq).
      nra. }
    rewrite sumN_minus in Hdiff.
    assert (Hlin : sumN Q (fun q : nat => wq q * C0) = C0).
    { rewrite sumN_scale_r, Hsum. lra. }
    rewrite Hlin in Hdiff.
    lra. }

  repeat match goal with |- _ /\ _ => split end.
  - exact HD.
  - exact Hgen.
  - exact Hcanon.
  - exact Hsup.
  - exact Hexp.
  - exact Hweighted.
Qed.
