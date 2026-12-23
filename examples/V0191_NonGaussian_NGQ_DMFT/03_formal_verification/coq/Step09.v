From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_log_rho (tau xi : R) : R :=
  ln (5 / 4) + ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2).

Definition Step09_rho (tau xi : R) : R :=
  (5 / 4) * exp ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2).

Lemma Step09_completion_square : forall tau xi : R,
  (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
    - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) +
      (25 / 18) * tau ^ 2.
Proof.
  intros tau xi.
  field; repeat split; try lra; try nra.
Qed.

Lemma Step09_abs_square_le : forall tau B : R,
  0 <= B -> Rabs tau <= B -> tau ^ 2 <= B ^ 2.
Proof.
  intros tau B HB Habs.
  unfold Rabs in Habs.
  destruct (Rcase_abs tau); nra.
Qed.

Lemma Step09_exponent_bound : forall tau xi B : R,
  0 <= B -> Rabs tau <= B ->
  (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 <=
    (25 / 18) * B ^ 2.
Proof.
  intros tau xi B HB Habs.
  assert (Hsq : tau ^ 2 <= B ^ 2) by (apply Step09_abs_square_le; assumption).
  pose proof (Step09_completion_square tau xi) as Hcomp.
  assert (Hq : 0 <= (9 / 32) * (xi + (25 / 9) * tau) ^ 2).
  { apply Rmult_le_pos.
    - lra.
    - apply pow2_ge_0. }
  assert (Hneg : - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) <= 0).
  { rewrite <- Ropp_0.
    apply Ropp_le_contravar.
    exact Hq. }
  assert (Hmain1 : - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) +
                     (25 / 18) * tau ^ 2 <=
                   (25 / 18) * tau ^ 2).
  { pose proof (Rplus_le_compat_r ((25 / 18) * tau ^ 2)
                 (- ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)) 0 Hneg) as Htmp.
    rewrite Rplus_0_l in Htmp.
    exact Htmp. }
  assert (Hscale : (25 / 18) * tau ^ 2 <= (25 / 18) * B ^ 2).
  { apply Rmult_le_compat_l.
    - lra.
    - exact Hsq. }
  rewrite Hcomp.
  apply Rle_trans with ((25 / 18) * tau ^ 2).
  - exact Hmain1.
  - exact Hscale.
Qed.

Lemma Step09_log_rho_completion : forall tau xi : R,
  Step09_log_rho tau xi =
    ln (5 / 4) - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 +
      (25 / 18) * tau ^ 2.
Proof.
  intros tau xi.
  unfold Step09_log_rho.
  rewrite (Step09_completion_square tau xi).
  field; repeat split; try lra; try nra.
Qed.

Lemma Step09_log_rho_bound : forall tau xi B : R,
  0 <= B -> Rabs tau <= B ->
  Step09_log_rho tau xi <= ln (5 / 4) + (25 / 18) * B ^ 2.
Proof.
  intros tau xi B HB Habs.
  unfold Step09_log_rho.
  apply (Rplus_le_compat_l (ln (5 / 4))).
  apply Step09_exponent_bound; assumption.
Qed.

Lemma Step09_rho_bound : forall tau xi B : R,
  0 <= B -> Rabs tau <= B ->
  Step09_rho tau xi <= (5 / 4) * exp ((25 / 18) * B ^ 2).
Proof.
  intros tau xi B HB Habs.
  assert (He : (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 <=
               (25 / 18) * B ^ 2).
  { apply Step09_exponent_bound; assumption. }
  assert (Hexp : exp ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2) <=
                 exp ((25 / 18) * B ^ 2)).
  { destruct (Rlt_le_dec ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2)
                          ((25 / 18) * B ^ 2)) as [Hlt | Hge].
    - apply Rlt_le. apply exp_increasing. exact Hlt.
    - assert (Heq : (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
                     (25 / 18) * B ^ 2) by (apply Rle_antisym; assumption).
      rewrite Heq. apply Rle_refl. }
  unfold Step09_rho.
  apply Rmult_le_compat_l.
  - lra.
  - exact Hexp.
Qed.

Lemma Step09_weighted_sum_bound :
  forall (Q : nat) (wq tau_q : nat -> R) (xi C : R),
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> Step09_rho (tau_q q) xi <= C) ->
    sumN Q (fun q : nat => wq q * Step09_rho (tau_q q) xi) <= C.
Proof.
  intros Q wq tau_q xi C Hw Hsum Hbound.
  assert (Hdiff : 0 <= sumN Q
      (fun q : nat => wq q * C - wq q * Step09_rho (tau_q q) xi)).
  { apply sumN_nonneg_base.
    intros q Hq.
    assert (Hwq := Hw q Hq).
    assert (Hrq := Hbound q Hq).
    replace (wq q * C - wq q * Step09_rho (tau_q q) xi)
      with (wq q * (C - Step09_rho (tau_q q) xi)) by ring.
    apply Rmult_le_pos; [exact Hwq | lra]. }
  rewrite sumN_minus, sumN_scale_r, Hsum in Hdiff.
  ring_simplify in Hdiff.
  lra.
Qed.

Theorem v0191_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_q : nat -> R) (xi B tau : R),
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_q q) <= B) ->
    0 <= B ->
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
       - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) +
         (25 / 18) * tau ^ 2) /\
    (Step09_log_rho tau xi =
       ln (5 / 4) - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 +
         (25 / 18) * tau ^ 2) /\
    (Rabs tau <= B ->
       Step09_log_rho tau xi <= ln (5 / 4) + (25 / 18) * B ^ 2) /\
    (Rabs tau <= B ->
       Step09_rho tau xi <= (5 / 4) * exp ((25 / 18) * B ^ 2)) /\
    (sumN Q (fun q : nat => wq q * Step09_rho (tau_q q) xi) <=
       (5 / 4) * exp ((25 / 18) * B ^ 2)).
Proof.
  intros Q wq tau_q xi B tau Hw Hsum Hbound HB.
  repeat match goal with |- _ /\ _ => split end.
  - apply Step09_completion_square.
  - apply Step09_log_rho_completion.
  - intros Habs. apply Step09_log_rho_bound; assumption.
  - intros Habs. apply Step09_rho_bound; assumption.
  - assert (Heach : forall q : nat, (q < Q)%nat ->
        Step09_rho (tau_q q) xi <= (5 / 4) * exp ((25 / 18) * B ^ 2)).
    { intros q Hq.
      apply Step09_rho_bound.
      - exact HB.
      - apply Hbound. exact Hq. }
    apply (Step09_weighted_sum_bound Q wq tau_q xi
             ((5 / 4) * exp ((25 / 18) * B ^ 2)) Hw Hsum Heach).
Qed.
