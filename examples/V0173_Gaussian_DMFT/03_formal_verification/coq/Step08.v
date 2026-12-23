From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0173_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau yD ytau : R),
  Hdd * Htt - Hdt ^ 2 <> 0 ->
  forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
  let aD := (Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2) in
  let atau := (- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2) in
  (
    (- (1 / 2) *
       ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
        (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
     (1 / 2) * (uD * aD + utau * atau) =
     - (1 / 2) *
       (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
    /\
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
     yD * uD + ytau * utau)
    /\
    (- (1 / 2) * (uD * aD + utau * atau) =
     - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
       (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
    /\
    (dot4 N M D4 Xhat
       {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
          p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
          p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
          p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
     - dot4 N M D4 Xhat Drift
     - dot4 N M D4 Xhat xi_step =
     dot4 N M D4 Xhat
       {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
          p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
          p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
          p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |})
  ).
Proof.
  intros Hdd Hdt Htt uD utau yD ytau Hdet N M D4 Xn Xnext Xhat Drift xi_step.
  cbn zeta.
  pose proof
    (eq17_traj_2d_fourier_hst_completion_of_squares
       Hdd Hdt Htt uD utau yD ytau Hdet) as H17.
  cbn zeta in H17.
  destruct H17 as [H17a [H17b H17c]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact H17a.
  - exact H17b.
  - exact H17c.
  - exact (eq42_post_hst_4sec_phase_grouping
             N M D4 Xn Xnext Xhat Drift xi_step).
Qed.
