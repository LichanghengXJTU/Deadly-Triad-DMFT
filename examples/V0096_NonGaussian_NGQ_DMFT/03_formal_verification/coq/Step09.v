From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step09_sumN_nonneg : forall (n : nat) (f : nat -> R),
  (forall i : nat, (i < n)%nat -> 0 <= f i) -> 0 <= sumN n f.
Proof.
  induction n as [| n IH]; intros f Hf.
  - cbn [sumN]. lra.
  - cbn [sumN].
    assert (H1 : 0 <= sumN n f).
    { apply IH. intros i Hi. apply Hf. lia. }
    assert (H2 : 0 <= f n).
    { apply Hf. lia. }
    lra.
Qed.

Lemma Step09_sumN_le : forall (n : nat) (f g : nat -> R),
  (forall i : nat, (i < n)%nat -> f i <= g i) -> sumN n f <= sumN n g.
Proof.
  intros n f g Hle.
  assert (Hdiff : 0 <= sumN n (fun i : nat => g i - f i)).
  { apply Step09_sumN_nonneg.
    intros i Hi.
    specialize (Hle i Hi).
    lra.
  }
  rewrite (sumN_minus n g f) in Hdiff.
  lra.
Qed.

Theorem v0096_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R) (Q : nat) (wq : nat -> R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps) /\
    sumN Q
      (fun q : nat =>
         wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0
           (a + INR q))
      <= 1 / (1 - eps) /\
    (eps = 1 / 4 -> 1 / (1 - eps) = 4 / 3).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q wq
         Heps Heps_lt Hsig_pi Hsig_mu0 Hwq_nonneg Hwq_sum.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a Heps Heps_lt Hsig_pi Hsig_mu0) as H43a.
  destruct H43a as [_ [[Hrho_pos Hrho_le] _]].
  assert (Hrho_le_q : forall q : nat, (q < Q)%nat ->
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a + INR q) <=
      1 / (1 - eps)).
  { intros q Hq.
    pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a + INR q)
      Heps Heps_lt Hsig_pi Hsig_mu0) as H43q.
    destruct H43q as [_ [[_ Hle_q] _]].
    exact Hle_q.
  }
  assert (Hsum_le :
    sumN Q
      (fun q : nat =>
         wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0
           (a + INR q)) <=
    sumN Q (fun q : nat => wq q * (1 / (1 - eps)))).
  { apply Step09_sumN_le.
    intros q Hq.
    apply Rmult_le_compat_l.
    - exact (Hwq_nonneg q Hq).
    - exact (Hrho_le_q q Hq).
  }
  assert (Hweighted :
    sumN Q
      (fun q : nat =>
         wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0
           (a + INR q)) <=
    1 / (1 - eps)).
  { apply (Rle_trans _ _ _ Hsum_le).
    rewrite (sumN_scale_r Q (1 / (1 - eps)) wq).
    rewrite Hwq_sum.
    lra.
  }
  split.
  - exact Hrho_pos.
  - split.
    + exact Hrho_le.
    + split.
      * exact Hweighted.
      * intro Heps4.
        rewrite Heps4.
        field; apply Rgt_not_eq; lra.
Qed.
