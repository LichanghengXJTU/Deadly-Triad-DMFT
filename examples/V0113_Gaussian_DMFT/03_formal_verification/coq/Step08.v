From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0113_step08_dual_hst_and_langevin_grouping :
  forall (N M : nat)
         (Hdd Hdt Htt uD utau yD ytau : R)
         (Xn Xnext Xhat Drift xi_step : Param3),
    (Hdd * Htt - Hdt ^ 2) <> 0 ->
    (
      - (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
           (Hdd * (((Htt * uD - Hdt * utau) /
                    (Hdd * Htt - Hdt ^ 2)) ^ 2) +
            2 * Hdt * ((Htt * uD - Hdt * utau) /
                       (Hdd * Htt - Hdt ^ 2)) *
              ((- Hdt * uD + Hdd * utau) /
               (Hdd * Htt - Hdt ^ 2)) +
            Htt * (((- Hdt * uD + Hdd * utau) /
                    (Hdd * Htt - Hdt ^ 2)) ^ 2))) -
      (1 / 2) *
        (uD * ((Htt * uD - Hdt * utau) /
               (Hdd * Htt - Hdt ^ 2)) +
         utau * ((- Hdt * uD + Hdd * utau) /
                  (Hdd * Htt - Hdt ^ 2))) =
      - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
    ) /\
    (
      Hdd * yD * ((Htt * uD - Hdt * utau) /
                  (Hdd * Htt - Hdt ^ 2)) +
      Hdt * (yD * ((- Hdt * uD + Hdd * utau) /
                   (Hdd * Htt - Hdt ^ 2)) +
             ytau * ((Htt * uD - Hdt * utau) /
                     (Hdd * Htt - Hdt ^ 2))) +
      Htt * ytau * ((- Hdt * uD + Hdd * utau) /
                    (Hdd * Htt - Hdt ^ 2)) =
      yD * uD + ytau * utau
    ) /\
    (
      - (1 / 2) *
        (uD * ((Htt * uD - Hdt * utau) /
               (Hdd * Htt - Hdt ^ 2)) +
         utau * ((- Hdt * uD + Hdd * utau) /
                  (Hdd * Htt - Hdt ^ 2))) =
      - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
    ) /\
    (
      dot3 N M Xhat
        {| p_w := fun j => p_w Xnext j - p_w Xn j;
           p_pi := fun j => p_pi Xnext j - p_pi Xn j;
           p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
           p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
           p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |}
    ).
Proof.
  intros N M Hdd Hdt Htt uD utau yD ytau Xn Xnext Xhat Drift xi_step Hdet.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (proj1 (eq17_traj_2d_fourier_hst_completion_of_squares
                    Hdd Hdt Htt uD utau yD ytau Hdet)).
  - exact (proj1 (proj2 (eq17_traj_2d_fourier_hst_completion_of_squares
                           Hdd Hdt Htt uD utau yD ytau Hdet))).
  - exact (proj2 (proj2 (eq17_traj_2d_fourier_hst_completion_of_squares
                           Hdd Hdt Htt uD utau yD ytau Hdet))).
  - exact (eq19_post_hst_linear_response_phase_grouping
             N M Xn Xnext Xhat Drift xi_step).
Qed.
