From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0106_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a gamma : R)
         (nstates : nat) (wq : nat -> R) (rho : nat -> R),
    0 < eps -> eps < 1 -> eps = 1 / 4 ->
    0 < sig_pi -> 0 < sig_mu0 ->
    (forall i, (i < nstates)%nat -> 0 <= wq i) ->
    sumN nstates wq = 1 ->
    (forall i, (i < nstates)%nat -> 0 < rho i) ->
    (forall i, (i < nstates)%nat -> rho i <= 1 / (1 - eps)) ->
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\
     (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
     (1 / (1 - (1 / 4)) = 4 / 3)) /\
    (1 / (1 - eps) = 4 / 3) /\
    (sumN nstates (fun i => wq i * (rho i) ^ 2) <= (1 / (1 - eps)) ^ 2) /\
    (sumN nstates (fun i => wq i * (rho i) ^ 4) <= (1 / (1 - eps)) ^ 4) /\
    ((1 / (1 - eps)) ^ 4 = (4 / 3) ^ 4) /\
    (gamma ^ 2 * sumN nstates (fun i => wq i * (rho i) ^ 2) <=
       gamma ^ 2 * (1 / (1 - eps)) ^ 2).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a gamma nstates wq rho
         Heps_pos Heps_lt Heps_quarter Hsigpi Hsigmu
         Hw_nonneg Hw_sum Hrho_pos Hrho_le.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps_pos Heps_lt Hsigpi Hsigmu) as H43.
  cbv zeta in H43.
  destruct H43 as [Hrho_eq [Hrho_bd [Heps43 _]]].
  destruct Hrho_bd as [Hrho_pos_val Hrho_le_val].
  cbv zeta.
  assert (Hratio : 1 / (1 - eps) = 4 / 3).
  { rewrite Heps_quarter. exact Heps43. }
  set (B := 1 / (1 - eps)) in *.
  assert (HB_eq : B = 4 / 3).
  { unfold B. exact Hratio. }
  assert (Hsq_bound : sumN nstates (fun i => wq i * (rho i) ^ 2) <= B ^ 2).
  { assert (Hdiff : 0 <= sumN nstates (fun i => wq i * B ^ 2 - wq i * (rho i) ^ 2)).
    { apply sumN_nonneg_base.
      intros i Hi.
      assert (Hwi : 0 <= wq i) by (apply Hw_nonneg; exact Hi).
      assert (Hri : 0 < rho i) by (apply Hrho_pos; exact Hi).
      assert (Hle : rho i <= B) by (apply Hrho_le; exact Hi).
      assert (HBr : 0 <= B - rho i) by lra.
      assert (HBp : 0 <= B + rho i) by lra.
      assert (Hsq0 : 0 <= B ^ 2 - (rho i) ^ 2).
      { replace (B ^ 2 - (rho i) ^ 2)
          with ((B - rho i) * (B + rho i)) by ring.
        apply Rmult_le_pos; assumption. }
      replace (wq i * B ^ 2 - wq i * (rho i) ^ 2)
        with (wq i * (B ^ 2 - (rho i) ^ 2)) by ring.
      apply Rmult_le_pos; [exact Hwi | exact Hsq0]. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hw_sum in Hdiff.
    lra. }
  assert (Hfour_bound : sumN nstates (fun i => wq i * (rho i) ^ 4) <= B ^ 4).
  { assert (Hdiff4 : 0 <= sumN nstates (fun i => wq i * B ^ 4 - wq i * (rho i) ^ 4)).
    { apply sumN_nonneg_base.
      intros i Hi.
      assert (Hwi : 0 <= wq i) by (apply Hw_nonneg; exact Hi).
      assert (Hri : 0 < rho i) by (apply Hrho_pos; exact Hi).
      assert (Hle : rho i <= B) by (apply Hrho_le; exact Hi).
      assert (HBr : 0 <= B - rho i) by lra.
      assert (HBp : 0 <= B + rho i) by lra.
      assert (Hsq0 : 0 <= B ^ 2 - (rho i) ^ 2).
      { replace (B ^ 2 - (rho i) ^ 2)
          with ((B - rho i) * (B + rho i)) by ring.
        apply Rmult_le_pos; assumption. }
      assert (HB2 : 0 <= B ^ 2) by nra.
      assert (Hr2 : 0 <= (rho i) ^ 2) by nra.
      assert (Hfour0 : 0 <= B ^ 4 - (rho i) ^ 4).
      { replace (B ^ 4 - (rho i) ^ 4)
          with ((B ^ 2 - (rho i) ^ 2) * (B ^ 2 + (rho i) ^ 2)) by ring.
        apply Rmult_le_pos; [exact Hsq0 | lra]. }
      replace (wq i * B ^ 4 - wq i * (rho i) ^ 4)
        with (wq i * (B ^ 4 - (rho i) ^ 4)) by ring.
      apply Rmult_le_pos; [exact Hwi | exact Hfour0]. }
    rewrite sumN_minus in Hdiff4.
    rewrite sumN_scale_r in Hdiff4.
    rewrite Hw_sum in Hdiff4.
    lra. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrho_eq.
  - exact Hrho_pos_val.
  - exact Hrho_le_val.
  - exact Heps43.
  - exact HB_eq.
  - exact Hsq_bound.
  - exact Hfour_bound.
  - rewrite HB_eq. reflexivity.
  - apply Rmult_le_compat_l.
    + nra.
    + exact Hsq_bound.
Qed.
