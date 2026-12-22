From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step09_upper (eps : R) : R := 1 / (1 - eps).
Definition step09_rho (eps L : R) : R := L / ((1 - eps) * L + eps).

Fixpoint step09_prod (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 1
  | S k => step09_prod k f * f k
  end.

Lemma step09_prod_nonneg : forall (n : nat) (f : nat -> R),
    (forall b : nat, 0 <= f b) -> 0 <= step09_prod n f.
Proof.
  induction n as [|n IH]; intros f Hf; simpl.
  - lra.
  - apply Rmult_le_pos.
    + apply IH; exact Hf.
    + apply Hf.
Qed.

Lemma step09_prod_le : forall (n : nat) (f g : nat -> R),
    (forall b : nat, 0 <= f b /\ f b <= g b) ->
    step09_prod n f <= step09_prod n g.
Proof.
  induction n as [|n IH]; intros f g Hfg; simpl.
  - lra.
  - assert (Hrec : step09_prod n f <= step09_prod n g).
    { apply IH; exact Hfg. }
    assert (Hpf : 0 <= step09_prod n f).
    { apply step09_prod_nonneg. intros b. destruct (Hfg b) as [H0 H1]. exact H0. }
    assert (Hfn : 0 <= f n).
    { destruct (Hfg n) as [H0 H1]. exact H0. }
    assert (Hfnle : f n <= g n).
    { destruct (Hfg n) as [H0 H1]. exact H1. }
    apply Rmult_le_compat; [exact Hpf | exact Hfn | exact Hrec | exact Hfnle].
Qed.

Lemma step09_weighted_le : forall (Q : nat) (wq f : nat -> R) (C : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> f q <= C) ->
    sumN Q (fun q => wq q * f q) <= C.
Proof.
  intros Q wq f C Hw Hsum Hf.
  assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * f q)).
  { apply sumN_nonneg_base.
    intros q Hq.
    specialize (Hw q Hq).
    specialize (Hf q Hq).
    nra.
  }
  rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
  lra.
Qed.

Theorem v0100_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a L_r gamma : R)
         (Q B : nat) (wq rho_q : nat -> R) (rho_qb : nat -> nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    0 < L_r ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 < rho_q q /\ rho_q q <= step09_upper eps) ->
    sumN Q (fun q => wq q * rho_q q) = 1 ->
    (forall q b, 0 <= rho_qb q b /\ rho_qb q b <= step09_upper eps) ->
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= step09_upper eps) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (0 < step09_rho eps L_r /\ step09_rho eps L_r <= step09_upper eps /\
     step09_upper eps - step09_rho eps L_r =
        eps / ((1 - eps) * ((1 - eps) * L_r + eps)) /\
     0 < (1 - eps) * L_r + eps) /\
    (sumN Q (fun q => wq q * step09_prod B (fun b => rho_qb q b ^ 2))
       <= step09_prod B (fun _ => (step09_upper eps) ^ 2)) /\
    ((forall q, (q < Q)%nat -> rho_q q ^ 2 <= rho_q q / (1 - eps)) /\
     (gamma ^ 2 * sumN Q (fun q => wq q * rho_q q ^ 2)
        <= gamma ^ 2 * step09_upper eps) /\
     sumN Q (fun q => wq q * rho_q q) = 1).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a L_r gamma Q B wq rho_q rho_qb
         Heps0 Heps1 Hsip Hsimu HL Hwq Hwsum Hrhoq HEq1 Hrhoqb.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a Heps0 Heps1 Hsip Hsimu) as H43.
  cbv zeta in H43.
  destruct H43 as [Hrho_eq [[Hrho_pos Hrho_le] [H43can [Hmu_eq Hmu_le]]]].
  assert (HD : 0 < (1 - eps) * L_r + eps) by nra.
  assert (Hne1 : 1 - eps <> 0) by (apply Rgt_not_eq; lra).
  assert (HneD : (1 - eps) * L_r + eps <> 0) by (apply Rgt_not_eq; exact HD).
  assert (HrhoL_pos : 0 < step09_rho eps L_r).
  { unfold step09_rho. unfold Rdiv.
    apply Rmult_lt_0_compat.
    - exact HL.
    - apply Rinv_0_lt_compat. exact HD. }
  assert (Hgap : step09_upper eps - step09_rho eps L_r =
                 eps / ((1 - eps) * ((1 - eps) * L_r + eps))).
  { unfold step09_upper, step09_rho.
    field; repeat split; try exact Hne1; try exact HneD; try lra; try nra;
      try (apply Rgt_not_eq; lra); try (apply Rgt_not_eq; nra). }
  assert (Hden_pos : 0 < (1 - eps) * ((1 - eps) * L_r + eps)) by nra.
  assert (Hgap_pos : 0 < step09_upper eps - step09_rho eps L_r).
  { rewrite Hgap. unfold Rdiv.
    apply Rmult_lt_0_compat.
    - exact Heps0.
    - apply Rinv_0_lt_compat. exact Hden_pos. }
  assert (HrhoL_le : step09_rho eps L_r <= step09_upper eps) by lra.
  assert (HU_pos : 0 < step09_upper eps).
  { unfold step09_upper, Rdiv.
    apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. lra. }
  assert (Hsqb : forall q b : nat,
      0 <= rho_qb q b ^ 2 /\ rho_qb q b ^ 2 <= (step09_upper eps) ^ 2).
  { intros q b. destruct (Hrhoqb q b) as [Hq0 Hqle]. split; nra. }
  assert (Hprod_q : forall q : nat, (q < Q)%nat ->
      step09_prod B (fun b => rho_qb q b ^ 2) <=
      step09_prod B (fun _ => (step09_upper eps) ^ 2)).
  { intros q Hq. apply step09_prod_le. intros b. exact (Hsqb q b). }
  assert (Hbatch : sumN Q (fun q => wq q * step09_prod B (fun b => rho_qb q b ^ 2))
       <= step09_prod B (fun _ => (step09_upper eps) ^ 2)).
  { apply step09_weighted_le with
       (f := fun q => step09_prod B (fun b => rho_qb q b ^ 2))
       (C := step09_prod B (fun _ => (step09_upper eps) ^ 2)).
    - exact Hwq.
    - exact Hwsum.
    - intros q Hq. exact (Hprod_q q Hq). }
  assert (HKpointU : forall q, (q < Q)%nat ->
      rho_q q ^ 2 <= rho_q q * step09_upper eps).
  { intros q Hq. destruct (Hrhoq q Hq) as [Hrpos Hrle]. nra. }
  assert (HKpoint : forall q, (q < Q)%nat ->
      rho_q q ^ 2 <= rho_q q / (1 - eps)).
  { intros q Hq.
    assert (Htmp : rho_q q ^ 2 <= rho_q q * step09_upper eps).
    { apply HKpointU; exact Hq. }
    replace (rho_q q / (1 - eps)) with (rho_q q * step09_upper eps).
    - exact Htmp.
    - unfold step09_upper. field; repeat split; try lra;
        try (apply Rgt_not_eq; lra). }
  assert (H_E2_le_U : sumN Q (fun q => wq q * rho_q q ^ 2) <= step09_upper eps).
  { assert (Hdiff2 : 0 <= sumN Q (fun q =>
        wq q * (rho_q q * step09_upper eps) - wq q * rho_q q ^ 2)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hw0 : 0 <= wq q) by (apply Hwq; exact Hq).
      assert (HKU : rho_q q ^ 2 <= rho_q q * step09_upper eps)
        by (apply HKpointU; exact Hq).
      nra. }
    rewrite sumN_minus in Hdiff2.
    assert (Hscaled : sumN Q (fun q => wq q * (rho_q q * step09_upper eps))
                      = step09_upper eps).
    { assert (Hsc : sumN Q (fun q => wq q * (rho_q q * step09_upper eps))
                     = sumN Q (fun q => (wq q * rho_q q) * step09_upper eps)).
      { apply sumN_ext. intros q Hq. ring. }
      rewrite Hsc. rewrite sumN_scale_r. rewrite HEq1. ring. }
    rewrite Hscaled in Hdiff2. lra. }
  assert (Hgamma : gamma ^ 2 * sumN Q (fun q => wq q * rho_q q ^ 2)
                    <= gamma ^ 2 * step09_upper eps).
  { apply Rmult_le_compat_l.
    - nra.
    - exact H_E2_le_U. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrho_pos.
  - unfold step09_upper; exact Hrho_le.
  - exact H43can.
  - exact HrhoL_pos.
  - exact HrhoL_le.
  - exact Hgap.
  - exact HD.
  - exact Hbatch.
  - exact HKpoint.
  - exact Hgamma.
  - exact HEq1.
Qed.
