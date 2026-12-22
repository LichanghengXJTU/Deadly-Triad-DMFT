From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_C (eps : R) : R := 1 / (1 - eps).

Definition step09_rho_rat (eps L : R) : R :=
  L / ((1 - eps) * L + eps).

Fixpoint step09_prod (B : nat) (f : nat -> R) : R :=
  match B with
  | O => 1
  | S k => step09_prod k f * f k
  end.

Lemma step09_pow_nonneg : forall (n : nat) (x : R),
    0 <= x -> 0 <= x ^ n.
Proof.
  intros n x Hx.
  induction n as [|k IH].
  - simpl. lra.
  - simpl. apply Rmult_le_pos; assumption.
Qed.

Lemma step09_pow_succ : forall (x : R) (n : nat),
    x ^ S n = x ^ n * x.
Proof.
  intros x n.
  simpl.
  ring.
Qed.

Lemma step09_product_bound :
  forall (B : nat) (rho_batch : nat -> R) (C : R),
    0 <= C ->
    (forall b : nat, 0 <= rho_batch b /\ rho_batch b <= C) ->
    step09_prod B (fun b : nat => (rho_batch b) ^ 2) <= (C ^ 2) ^ B.
Proof.
  intros B.
  induction B as [|k IH].
  - intros rho_batch C HC H. simpl. lra.
  - intros rho_batch C HC H.
    rewrite step09_pow_succ.
    simpl.
    specialize (IH rho_batch C HC H).
    assert (Hk := H k).
    destruct Hk as [Hk0 Hkle].
    assert (Hsq_nonneg : 0 <= (rho_batch k) ^ 2) by nra.
    assert (Hsq_le : (rho_batch k) ^ 2 <= C ^ 2).
    { replace ((rho_batch k) ^ 2) with ((rho_batch k) * (rho_batch k)) by ring.
      replace (C ^ 2) with (C * C) by ring.
      apply Rmult_le_compat; lra. }
    assert (HC2_nonneg : 0 <= C ^ 2) by nra.
    assert (Hpow_nonneg : 0 <= (C ^ 2) ^ k) by
      (apply step09_pow_nonneg; exact HC2_nonneg).
    apply Rle_trans with ((C ^ 2) ^ k * (rho_batch k) ^ 2).
    + apply Rmult_le_compat_r; [exact Hsq_nonneg | exact IH].
    + apply Rmult_le_compat_l; [exact Hpow_nonneg | exact Hsq_le].
Qed.

Theorem v0091_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a gamma Lval : R)
         (Q B : nat) (wq : nat -> R) (a_seq a_batch : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    0 < Lval ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    sumN Q (fun q : nat =>
      wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_seq q)) = 1 ->
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= step09_C eps) /\
    (0 < step09_rho_rat eps Lval /\ step09_rho_rat eps Lval <= step09_C eps) /\
    (step09_C eps - step09_rho_rat eps Lval =
      eps / ((1 - eps) * ((1 - eps) * Lval + eps))) /\
    (0 <= step09_C eps - step09_rho_rat eps Lval) /\
    (eps <= (1 - eps) * Lval + eps /\ 0 < (1 - eps) * Lval + eps) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (sumN Q (fun q : nat => wq q * step09_C eps) = step09_C eps) /\
    (sumN Q (fun q : nat =>
       wq q * (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_seq q)) ^ 2)
       <= step09_C eps) /\
    (gamma ^ 2 *
       sumN Q (fun q : nat =>
         wq q * (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_seq q)) ^ 2)
       <= gamma ^ 2 * step09_C eps) /\
    (step09_prod B (fun b : nat =>
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b)) ^ 2)
       <= (step09_C eps ^ 2) ^ B) /\
    (eps = 1 / 4 ->
       step09_prod B (fun b : nat =>
         (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b)) ^ 2)
         <= ((4 / 3) ^ 2) ^ B).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a gamma Lval Q B wq a_seq a_batch
         Heps0 Heps1 Hsigpi Hsigmu HL Hw_nonneg Hsumw Hmean.
  unfold step09_C in *.
  set (Cmix := 1 / (1 - eps)) in *.
  assert (H1me : 0 < 1 - eps) by lra.
  assert (HCpos : 0 < Cmix).
  { unfold Cmix. unfold Rdiv.
    apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. exact H1me. }
  assert (HCnonneg : 0 <= Cmix) by lra.
  assert (Hprod_pos : 0 < (1 - eps) * Lval) by
    (apply Rmult_lt_0_compat; assumption).
  assert (Hden_pos : 0 < (1 - eps) * Lval + eps) by lra.
  assert (Hden2_pos : 0 < (1 - eps) * ((1 - eps) * Lval + eps)) by
    (apply Rmult_lt_0_compat; assumption).
  assert (Hnz1 : 1 - eps <> 0) by (apply Rgt_not_eq; lra).
  assert (Hnzden : (1 - eps) * Lval + eps <> 0) by
    (apply Rgt_not_eq; exact Hden_pos).
  assert (Hnzden2 : (1 - eps) * ((1 - eps) * Lval + eps) <> 0) by
    (apply Rgt_not_eq; exact Hden2_pos).
  assert (Hepsnz : eps <> 0) by (apply Rgt_not_eq; exact Heps0).
  assert (HLnz : Lval <> 0) by (apply Rgt_not_eq; exact HL).
  destruct (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
              eps m_pi m_mu0 sig_pi sig_mu0 a Heps0 Heps1 Hsigpi Hsigmu)
    as [Hrho_eq_a [Hrho_bound_a [Hcan_a Hprod_a]]].
  assert (Hdiff_ident :
    Cmix - step09_rho_rat eps Lval =
    eps / ((1 - eps) * ((1 - eps) * Lval + eps))).
  { unfold Cmix, step09_rho_rat.
    field.
    repeat split; assumption. }
  assert (Hdiff_nonneg : 0 <= Cmix - step09_rho_rat eps Lval).
  { rewrite Hdiff_ident.
    apply Rlt_le.
    unfold Rdiv.
    apply Rmult_lt_0_compat.
    - exact Heps0.
    - apply Rinv_0_lt_compat. exact Hden2_pos. }
  assert (HE_rho2_le_C :
    sumN Q (fun q : nat =>
      wq q * (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_seq q)) ^ 2) <= Cmix).
  { set (rs := fun q : nat =>
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_seq q)).
    assert (Hmean_rs : sumN Q (fun q : nat => wq q * rs q) = 1).
    { unfold rs. exact Hmean. }
    assert (Hpoint : forall q : nat, (q < Q)%nat ->
        wq q * (rs q) ^ 2 <= wq q * (Cmix * rs q)).
    { intros q Hq.
      destruct (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                  eps m_pi m_mu0 sig_pi sig_mu0 (a_seq q)
                  Heps0 Heps1 Hsigpi Hsigmu)
        as [_ [Hboundq _]].
      destruct Hboundq as [Hposq Hleqq].
      assert (Hwq : 0 <= wq q) by (apply Hw_nonneg; exact Hq).
      apply Rmult_le_compat_l.
      - exact Hwq.
      - replace ((rs q) ^ 2) with ((rs q) * (rs q)) by ring.
        apply Rmult_le_compat_r.
        + apply Rlt_le; exact Hposq.
        + exact Hleqq. }
    assert (Hdiff_sum : 0 <= sumN Q (fun q : nat =>
        wq q * (Cmix * rs q) - wq q * (rs q) ^ 2)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hpoint q Hq).
      lra. }
    rewrite sumN_minus in Hdiff_sum.
    assert (Hsum_le : sumN Q (fun q : nat => wq q * (rs q) ^ 2) <=
                      sumN Q (fun q : nat => wq q * (Cmix * rs q))).
    { lra. }
    assert (Hscaled :
       sumN Q (fun q : nat => wq q * (Cmix * rs q)) =
       Cmix * sumN Q (fun q : nat => wq q * rs q)).
    { transitivity (sumN Q (fun q : nat => Cmix * (wq q * rs q))).
      - apply sumN_ext. intros q Hq. ring.
      - apply sumN_scale_l. }
    assert (HrhsC :
       sumN Q (fun q : nat => wq q * (Cmix * rs q)) = Cmix).
    { rewrite Hscaled, Hmean_rs. ring. }
    rewrite <- HrhsC. exact Hsum_le. }
  assert (Hbatch : forall b : nat,
      0 <= rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b) /\
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b) <= Cmix).
  { intros b.
    destruct (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b)
                Heps0 Heps1 Hsigpi Hsigmu)
      as [_ [Hbnd _]].
    destruct Hbnd as [Hpb Hleb].
    split; [apply Rlt_le; exact Hpb | exact Hleb]. }
  assert (HprodC :
    step09_prod B (fun b : nat =>
      (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b)) ^ 2)
      <= (Cmix ^ 2) ^ B).
  { exact (step09_product_bound B
      (fun b : nat => rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_batch b))
      Cmix HCnonneg Hbatch). }
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 Hrho_bound_a).
  - exact (proj2 Hrho_bound_a).
  - unfold step09_rho_rat, Rdiv.
    apply Rmult_lt_0_compat.
    + exact HL.
    + apply Rinv_0_lt_compat. exact Hden_pos.
  - lra.
  - exact Hdiff_ident.
  - exact Hdiff_nonneg.
  - assert (Hpart : 0 <= (1 - eps) * Lval) by (apply Rlt_le; exact Hprod_pos).
    lra.
  - exact Hden_pos.
  - exact Hcan_a.
  - rewrite sumN_scale_r.
    rewrite Hsumw.
    ring.
  - exact HE_rho2_le_C.
  - apply Rmult_le_compat_l.
    + nra.
    + exact HE_rho2_le_C.
  - exact HprodC.
  - intros Hquarter.
    assert (HCeq : Cmix = 4 / 3) by
      (unfold Cmix; rewrite Hquarter; exact Hcan_a).
    rewrite HCeq in HprodC.
    exact HprodC.
Qed.
