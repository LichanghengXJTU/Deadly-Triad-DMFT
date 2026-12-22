From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step09_sumN_nonneg :
  forall (n : nat) (f : nat -> R),
    (forall i, (i < n)%nat -> 0 <= f i) ->
    0 <= sumN n f.
Proof.
  induction n as [| n IH]; intros f Hf.
  - simpl. lra.
  - simpl.
    assert (Hn : 0 <= f n).
    { apply Hf. apply Nat.lt_succ_diag_r. }
    assert (Hlt : forall i, (i < n)%nat -> 0 <= f i).
    { intros i Hi. apply Hf. apply Nat.lt_trans with n.
      - exact Hi.
      - apply Nat.lt_succ_diag_r. }
    pose proof (IH f Hlt) as Hsum.
    lra.
Qed.

Lemma Step09_weighted_second_moment_bound :
  forall (Q : nat) (w r : nat -> R) (B : R),
    (forall i, (i < Q)%nat -> 0 <= w i) ->
    sumN Q (fun i => w i * r i) = 1 ->
    (forall i, (i < Q)%nat -> 0 < r i) ->
    (forall i, (i < Q)%nat -> r i <= B) ->
    sumN Q (fun i => w i * (r i ^ 2)) <= B.
Proof.
  intros Q w r B Hw Hfirst Hrpos Hrle.
  assert (Hpt : forall i, (i < Q)%nat ->
             w i * (r i ^ 2) <= w i * (B * r i)).
  { intros i Hi.
    assert (Hsquare : r i ^ 2 <= B * r i).
    { replace (r i ^ 2) with (r i * r i) by ring.
      apply Rmult_le_compat_r.
      - pose proof (Hrpos i Hi); lra.
      - apply Hrle; exact Hi. }
    apply Rmult_le_compat_l.
    - apply Hw; exact Hi.
    - exact Hsquare. }
  assert (Hdiff : 0 <= sumN Q (fun i => w i * (B * r i) - w i * (r i ^ 2))).
  { apply Step09_sumN_nonneg.
    intros i Hi; specialize (Hpt i Hi); lra. }
  rewrite sumN_minus in Hdiff.
  assert (Hscale : sumN Q (fun i => w i * (B * r i)) =
                   B * sumN Q (fun i => w i * r i)).
  { rewrite <- (sumN_scale_l Q B (fun i => w i * r i)).
    apply sumN_ext. intros i Hi. ring. }
  rewrite Hscale, Hfirst in Hdiff.
  lra.
Qed.

Theorem v0098_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a Lpos : R)
         (Q : nat) (a_arr wq : nat -> R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    0 < Lpos ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q (fun q => wq q * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q)) = 1 ->
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)) /\
    (0 < (1 - eps) * Lpos + eps /\
     0 < Lpos / ((1 - eps) * Lpos + eps) /\
     1 / (1 - eps) - Lpos / ((1 - eps) * Lpos + eps) =
       eps / ((1 - eps) * ((1 - eps) * Lpos + eps)) /\
     0 < 1 / (1 - eps) - Lpos / ((1 - eps) * Lpos + eps)) /\
    (sumN Q (fun q => wq q *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q)) ^ 2)
     <= 1 / (1 - eps)).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Lpos Q a_arr wq
         Heps_pos Heps_lt Hsigpi_pos Hsigmu0_pos HLpos Hwq Hmoment.

  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps_pos Heps_lt Hsigpi_pos Hsigmu0_pos) as H43a.
  destruct H43a as [_ [Hpair_a [H43id _]]].
  destruct Hpair_a as [Hrho_a_pos Hrho_a_le].

  assert (H_one_minus_pos : 0 < 1 - eps) by lra.
  assert (Hterm_pos : 0 < (1 - eps) * Lpos).
  { apply Rmult_lt_0_compat; assumption. }
  assert (HDpos : 0 < (1 - eps) * Lpos + eps) by lra.
  assert (Hprod_pos : 0 < (1 - eps) * ((1 - eps) * Lpos + eps)).
  { apply Rmult_lt_0_compat; [exact H_one_minus_pos | exact HDpos]. }

  assert (HgapEq : 1 / (1 - eps) - Lpos / ((1 - eps) * Lpos + eps) =
                   eps / ((1 - eps) * ((1 - eps) * Lpos + eps))).
  { field; repeat split;
      try (intro Htmp; lra);
      try (intro Htmp; apply Rmult_integral in Htmp;
           destruct Htmp as [Htmp1 | Htmp2]; lra). }

  assert (HgapPos : 0 < 1 / (1 - eps) - Lpos / ((1 - eps) * Lpos + eps)).
  { rewrite HgapEq.
    unfold Rdiv.
    apply Rmult_lt_0_compat.
    - exact Heps_pos.
    - apply Rinv_0_lt_compat.
      exact Hprod_pos. }

  assert (Hrho_arr_pos : forall q, (q < Q)%nat ->
            0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q)).
  { intros q Hq.
    pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                  eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q)
                  Heps_pos Heps_lt Hsigpi_pos Hsigmu0_pos) as Hq43.
    destruct Hq43 as [_ [Hpair_q _]].
    exact (proj1 Hpair_q). }

  assert (Hrho_arr_le : forall q, (q < Q)%nat ->
            rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q) <= 1 / (1 - eps)).
  { intros q Hq.
    pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                  eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q)
                  Heps_pos Heps_lt Hsigpi_pos Hsigmu0_pos) as Hq43.
    destruct Hq43 as [_ [Hpair_q _]].
    exact (proj2 Hpair_q). }

  assert (Hweighted :
            sumN Q (fun q => wq q *
              (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q)) ^ 2)
            <= 1 / (1 - eps)).
  { exact (Step09_weighted_second_moment_bound Q wq
             (fun q => rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a_arr q))
             (1 / (1 - eps)) Hwq Hmoment Hrho_arr_pos Hrho_arr_le). }

  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact H43id.
  - exact Hrho_a_pos.
  - exact Hrho_a_le.
  - exact HDpos.
  - unfold Rdiv.
    apply Rmult_lt_0_compat.
    + exact HLpos.
    + apply Rinv_0_lt_compat; exact HDpos.
  - exact HgapEq.
  - exact HgapPos.
  - exact Hweighted.
Qed.
