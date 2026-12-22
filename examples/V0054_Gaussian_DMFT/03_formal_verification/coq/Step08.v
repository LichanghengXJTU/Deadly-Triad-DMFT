From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0054_step08_dual_hst_and_langevin_grouping :
  forall (N M : nat) (Hdd Hdt Htt uD utau yD ytau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (Xn Xnext Xhat Drift xi_step : Param3),
      let detH := Hdd * Htt - Hdt ^ 2 in
      let aD := (Htt * uD - Hdt * utau) / detH in
      let atau := (- Hdt * uD + Hdd * utau) / detH in
      (
        (
          (- (1 / 2) *
             ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
              (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
           - (1 / 2) * (uD * aD + utau * atau)
           = - (1 / 2) *
               (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
          /\
          (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
           = yD * uD + ytau * utau)
          /\
          (- (1 / 2) * (uD * aD + utau * atau)
           = - (1 / (2 * detH)) *
               (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
        )
        /\
        (dot3 N M Xhat
           {| p_w := fun j => p_w Xnext j - p_w Xn j;
              p_pi := fun j => p_pi Xnext j - p_pi Xn j;
              p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
         - dot3 N M Xhat Drift - dot3 N M Xhat xi_step
         =
         dot3 N M Xhat
           {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
              p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
              p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |})
      ).
Proof.
  intros N M Hdd Hdt Htt uD utau yD ytau Hdet Xn Xnext Xhat Drift xi_step.
  cbv zeta.
  pose proof
    (eq17_traj_2d_fourier_hst_completion_of_squares
       Hdd Hdt Htt uD utau yD ytau Hdet) as H17.
  cbv zeta in H17.
  destruct H17 as [H17a [H17b H17c]].
  pose proof
    (eq19_post_hst_linear_response_phase_grouping
       N M Xn Xnext Xhat Drift xi_step) as H19.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact H17a.
  - exact H17b.
  - exact H17c.
  - exact H19.
Qed.
