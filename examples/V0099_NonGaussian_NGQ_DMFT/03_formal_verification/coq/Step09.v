From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step09_le_sub_nonneg : forall x y : R, x <= y -> 0 <= y - x.
Proof.
  intros x y Hxy.
  lra.
Qed.

Lemma Step09_sub_nonneg_le : forall x y : R, 0 <= y - x -> x <= y.
Proof.
  intros x y Hxy.
  lra.
Qed.

Lemma Step09_w_sq_le :
  forall (w r c : R), 0 <= w -> 0 <= r -> r <= c ->
    w * (r * r) <= c * (w * r).
Proof.
  intros w r c Hw Hr Hrc.
  assert (Hdiff : 0 <= c - r) by lra.
  assert (Hprod : 0 <= r * (c - r)) by (apply Rmult_le_pos; [exact Hr | exact Hdiff]).
  assert (Hsq : r * r <= c * r).
  { assert (Hnonneg : 0 <= c * r - r * r).
    { replace (c * r - r * r) with (r * (c - r)) by ring.
      exact Hprod. }
    lra. }
  assert (Hmul : w * (r * r) <= w * (c * r)).
  { apply Rmult_le_compat_l; [exact Hw | exact Hsq]. }
  replace (c * (w * r)) with (w * (c * r)) by ring.
  exact Hmul.
Qed.

Theorem v0099_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (Q : nat) (wq rho_seq : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= rho_seq q) ->
    (forall q : nat, (q < Q)%nat -> rho_seq q <= 1 / (1 - eps)) ->
    sumN Q (fun q : nat => wq q * rho_seq q) = 1 ->
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
       = rho_mix_rational eps
           (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))) /\
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)) /\
    (forall L0 : R, 0 < L0 ->
       1 / (1 - eps) - L0 / ((1 - eps) * L0 + eps)
       = eps / ((1 - eps) * ((1 - eps) * L0 + eps))) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (sumN Q (fun q : nat => wq q * rho_seq q ^ 2) <= 1 / (1 - eps)).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q wq rho_seq
         Heps Hlt Hsig_pi Hsig_mu0 Hw_nonneg Hw_sum
         Hrho_nonneg Hrho_ub Hmean.
  pose proof
    (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
       eps m_pi m_mu0 sig_pi sig_mu0 a
       Heps Hlt Hsig_pi Hsig_mu0) as H43.
  simpl in H43.
  destruct H43 as [Hrho_eq [Hrho_bound [Hcanon Htail]]].
  destruct Hrho_bound as [Hrho_pos Hrho_ub_val].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Hrho_eq.
  - exact Hrho_pos.
  - exact Hrho_ub_val.
  - intros L0 HL0.
    assert (Heps_pos : 0 < 1 - eps) by lra.
    assert (Hdelta : 1 - eps <> 0) by (apply Rgt_not_eq; exact Heps_pos).
    assert (Hprod_pos : 0 < (1 - eps) * L0)
      by (apply Rmult_lt_0_compat; [exact Heps_pos | exact HL0]).
    assert (Hden_pos : 0 < (1 - eps) * L0 + eps) by lra.
    assert (Hdelta_den : (1 - eps) * L0 + eps <> 0)
      by (apply Rgt_not_eq; exact Hden_pos).
    assert (Hfull_pos : 0 < (1 - eps) * ((1 - eps) * L0 + eps))
      by (apply Rmult_lt_0_compat; [exact Heps_pos | exact Hden_pos]).
    assert (Hdelta_full : (1 - eps) * ((1 - eps) * L0 + eps) <> 0)
      by (apply Rgt_not_eq; exact Hfull_pos).
    field; repeat split; assumption.
  - exact Hcanon.
  - assert (Hterm : forall q : nat, (q < Q)%nat ->
        wq q * rho_seq q ^ 2
        <= (1 / (1 - eps)) * (wq q * rho_seq q)).
    { intros q Hq.
      specialize (Hw_nonneg q Hq) as Hwq0.
      specialize (Hrho_nonneg q Hq) as Hrq0.
      specialize (Hrho_ub q Hq) as Hrq_ub.
      assert (Hsqq : rho_seq q ^ 2 = rho_seq q * rho_seq q) by (simpl; ring).
      rewrite Hsqq.
      exact (Step09_w_sq_le (wq q) (rho_seq q) (1 / (1 - eps))
              Hwq0 Hrq0 Hrq_ub). }
    assert (Hdiff : 0 <=
       sumN Q (fun q : nat =>
         (1 / (1 - eps)) * (wq q * rho_seq q)
         - wq q * rho_seq q ^ 2)).
    { apply sumN_nonneg_base.
      intros q Hq.
      specialize (Hterm q Hq).
      apply Step09_le_sub_nonneg.
      exact Hterm. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_l in Hdiff.
    rewrite Hmean in Hdiff.
    rewrite Rmult_1_r in Hdiff.
    apply Step09_sub_nonneg_le.
    exact Hdiff.
Qed.
