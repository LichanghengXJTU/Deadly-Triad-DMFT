From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_Qgen (tau xi sig_mu sig_pi : R) : R :=
  - (((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)) + xi ^ 2 / 2.

Definition Step09_QgenComp (tau xi sig_mu sig_pi : R) : R :=
  - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
      (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
  + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)).

Definition Step09_Qcan (tau xi : R) : R :=
  - ((25 / 32) * (xi + tau) ^ 2) + xi ^ 2 / 2.

Definition Step09_Qcomp (tau xi : R) : R :=
  - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) + (25 / 18) * tau ^ 2.

Definition Step09_C (B_tau : R) : R := (25 / 18) * B_tau ^ 2.

Definition Step09_rhoCompact (L : R) : R := 4 * L / (3 * L + 1).

Lemma Step09_Qcomp_bound :
  forall tau xi B_tau : R,
    0 <= B_tau ->
    Rabs tau <= B_tau ->
    Step09_Qcomp tau xi <= Step09_C B_tau.
Proof.
  intros tau xi B_tau HB Habs.
  assert (Hsq : tau ^ 2 <= B_tau ^ 2).
  { unfold Rabs in Habs. destruct (Rcase_abs tau); nra. }
  unfold Step09_Qcomp, Step09_C.
  set (u := xi + (25 / 9) * tau).
  assert (Hu2 : 0 <= u ^ 2) by (simpl; nra).
  assert (Hc1 : 0 < 9 / 32).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. lra. }
  assert (Hterm1 : 0 <= (9 / 32) * u ^ 2).
  { apply Rmult_le_pos; [left; exact Hc1 | exact Hu2]. }
  assert (Hc2 : 0 < 25 / 18).
  { unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. lra. }
  assert (Hterm2 : (25 / 18) * tau ^ 2 <= (25 / 18) * B_tau ^ 2).
  { apply Rmult_le_compat_l; [left; exact Hc2 | exact Hsq]. }
  assert (Hneg : - ((9 / 32) * u ^ 2) <= 0) by lra.
  lra.
Qed.

Theorem v0255_ngq_step09_compact_measure_pole_elimination :
  forall (Qn : nat) (wq : nat -> R) (tau_q xi_q : nat -> R)
         (tau xi B_tau sig_mu sig_pi L_B : R),
    (sumN Qn wq = 1) ->
    (forall q, (q < Qn)%nat -> 0 <= wq q) ->
    (forall q, (q < Qn)%nat -> Rabs (tau_q q) <= B_tau) ->
    (0 <= B_tau) ->
    (Rabs tau <= B_tau) ->
    (0 < sig_pi) ->
    (0 < sig_mu ^ 2 - sig_pi ^ 2) ->
    (0 < L_B) ->
    (Step09_Qgen tau xi sig_mu sig_pi = Step09_QgenComp tau xi sig_mu sig_pi) /\
    (Step09_Qcan tau xi = Step09_Qcomp tau xi) /\
    (Step09_Qcomp tau xi <= Step09_C B_tau) /\
    (sumN Qn (fun q => wq q * Step09_Qcomp (tau_q q) (xi_q q)) <= Step09_C B_tau) /\
    (0 < Step09_rhoCompact L_B) /\
    (Step09_rhoCompact L_B < 4 / 3).
Proof.
  intros Qn wq tau_q xi_q tau xi B_tau sig_mu sig_pi L_B
         HN Hw Htau_q HB Htau Hpi Hdelta HL.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold Step09_Qgen, Step09_QgenComp.
    assert (Hpi_ne : sig_pi <> 0) by lra.
    assert (HDelta_ne : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by lra.
    field; repeat split; try lra; try nra; try assumption.
  - unfold Step09_Qcan, Step09_Qcomp.
    field; repeat split; try lra; try nra.
  - apply Step09_Qcomp_bound; assumption.
  - assert (Hpart : forall q, (q < Qn)%nat ->
        Step09_Qcomp (tau_q q) (xi_q q) <= Step09_C B_tau).
    { intros q Hq.
      apply Step09_Qcomp_bound.
      + exact HB.
      + exact (Htau_q q Hq). }
    assert (Hdiff : 0 <= sumN Qn
      (fun q => wq q * Step09_C B_tau -
                wq q * Step09_Qcomp (tau_q q) (xi_q q))).
    { apply sumN_nonneg_base. intros q Hq.
      specialize (Hw q Hq).
      specialize (Hpart q Hq).
      nra. }
    rewrite sumN_minus, sumN_scale_r, HN in Hdiff.
    lra.
  - unfold Step09_rhoCompact, Rdiv.
    apply Rmult_lt_0_compat.
    + nra.
    + apply Rinv_0_lt_compat. nra.
  - unfold Step09_rhoCompact.
    assert (HD : 0 < 3 * L_B + 1) by nra.
    assert (HDne : 3 * L_B + 1 <> 0) by lra.
    assert (Heq : 4 / 3 - (4 * L_B) / (3 * L_B + 1)
                = 4 / (3 * (3 * L_B + 1))).
    { field; repeat split; try lra; try nra; try assumption. }
    assert (Hpos : 0 < 4 / (3 * (3 * L_B + 1))).
    { unfold Rdiv. apply Rmult_lt_0_compat.
      + lra.
      + apply Rinv_0_lt_compat. nra. }
    lra.
Qed.
