From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0067_step09_tilted_gaussian_and_wick_moments :
  forall (eps piVal mu0Val sig_pi sig_mu0 : R)
         (mD mtau Cdd Cdt Ctt : R)
         (Omega : Type) (B2 : BiStdNormal Omega),
    0 < eps -> eps < 1 ->
    0 < piVal -> 0 < mu0Val ->
    0 < sig_pi -> 0 < sig_mu0 ->
    ((1 - eps) * piVal + eps * mu0Val) *
      (piVal / ((1 - eps) * piVal + eps * mu0Val)) = piVal
    /\
    ((1 - eps) * piVal + eps * mu0Val) *
      (piVal / ((1 - eps) * piVal + eps * mu0Val)) ^ 2
      <= (1 / (1 - eps)) * piVal
    /\
    (1 / (1 - 1 / 4) = 4 / 3)
    /\
    (((mD ^ 2) * (mtau ^ 2) + mD ^ 2 * Ctt + Cdd * mtau ^ 2
       + sumN 3 (fun i : nat =>
           match i with
           | O => Cdd * Ctt
           | S O => Cdt * Cdt
           | S (S O) => Cdt * Cdt
           | _ => 0%R
           end)
       + 4 * mD * mtau * Cdt)
      =
      ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt)
       + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2)).
Proof.
  intros eps piVal mu0Val sig_pi sig_mu0 mD mtau Cdd Cdt Ctt Omega B2
         Heps0 Heps1 Hpi Hmu0 Hsigpi Hsigmu0.
  assert (Heq43 := @eq43_behavior_B_mixture_importance_ratio_and_tight_bound).
  assert (Heq25 := @eq25_wick_2d_gaussian_moments_1_to_4).
  assert (H1e : 0 < 1 - eps) by lra.
  assert (HA : 0 < (1 - eps) * piVal)
    by (apply Rmult_lt_0_compat; assumption).
  assert (HB : 0 < eps * mu0Val)
    by (apply Rmult_lt_0_compat; assumption).
  assert (HM : 0 < (1 - eps) * piVal + eps * mu0Val) by lra.
  set (M := (1 - eps) * piVal + eps * mu0Val) in *.
  split.
  { field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; exact HM). }
  split.
  { assert (Heq2 : M * (piVal / M) ^ 2 = piVal ^ 2 / M)
      by (field; repeat split; try lra; try nra;
          try (apply Rgt_not_eq; exact HM)).
    rewrite Heq2.
    apply (Rmult_le_reg_l (M * (1 - eps)));
      [apply Rmult_lt_0_compat; assumption|].
    replace ((M * (1 - eps)) * (piVal ^ 2 / M))
      with (piVal ^ 2 * (1 - eps))
      by (field; repeat split; try lra; try nra;
          try (apply Rgt_not_eq; exact HM);
          try (apply Rgt_not_eq; exact H1e)).
    replace ((M * (1 - eps)) * ((1 / (1 - eps)) * piVal))
      with (piVal * M)
      by (field; repeat split; try lra; try nra;
          try (apply Rgt_not_eq; exact HM);
          try (apply Rgt_not_eq; exact H1e)).
    assert (Hterm : 0 <= piVal * eps * mu0Val)
      by (apply Rmult_le_pos;
          [apply Rmult_le_pos; lra | lra]).
    unfold M. nra. }
  split.
  { field; repeat split; lra. }
  { cbn [sumN]. ring. }
Qed.
