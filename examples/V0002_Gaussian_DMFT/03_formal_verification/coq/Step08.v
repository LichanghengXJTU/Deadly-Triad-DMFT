From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0002_step08_dual_hst_and_langevin_grouping :
  forall (N M : nat)
         (Hdd Hdt Htt uD utau yD ytau : R)
         (X_n X_next X_hat b_bar zeta_step : Param3),
  Hdd * Htt - Hdt ^ 2 <> 0 ->
  (let detH := Hdd * Htt - Hdt ^ 2 in
   let aD := (Htt * uD - Hdt * utau) / detH in
   let atau := (- Hdt * uD + Hdd * utau) / detH in
     (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                   (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
        - (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) /\
     (- (1 / 2) * (uD * aD + utau * atau) =
      - (1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
  (dot3 N M X_hat
     {| p_w := fun j => p_w X_next j - p_w X_n j;
        p_pi := fun j => p_pi X_next j - p_pi X_n j;
        p_mu := fun j => p_mu X_next j - p_mu X_n j |}
   - dot3 N M X_hat b_bar
   - dot3 N M X_hat zeta_step =
   dot3 N M X_hat
     {| p_w := fun j => p_w X_next j - (p_w X_n j + p_w b_bar j + p_w zeta_step j);
        p_pi := fun j => p_pi X_next j - (p_pi X_n j + p_pi b_bar j + p_pi zeta_step j);
        p_mu := fun j => p_mu X_next j - (p_mu X_n j + p_mu b_bar j + p_mu zeta_step j) |}).

Proof.
  intros N M Hdd Hdt Htt uD utau yD ytau X_n X_next X_hat b_bar zeta_step HNdet.
  split.
  - exact (eq17_traj_2d_fourier_hst_completion_of_squares
             Hdd Hdt Htt uD utau yD ytau HNdet).
  - exact (eq19_post_hst_linear_response_phase_grouping
             N M X_n X_next X_hat b_bar zeta_step).
Qed.
