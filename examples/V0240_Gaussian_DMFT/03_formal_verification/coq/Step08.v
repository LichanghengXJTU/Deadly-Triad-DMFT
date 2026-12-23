From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0240_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
  let det := Hdd * Htt - Hdt ^ 2 in
  det <> 0 ->
  forall (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
  dot3 N M Xhat {| p_w := fun j => p_w Xnext j - p_w Xn j;
                    p_pi := fun j => p_pi Xnext j - p_pi Xn j;
                    p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
  - dot3 N M Xhat Drift - dot3 N M Xhat xi_step
  + (- (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / det)
                   + utau * ((- Hdt * uD + Hdd * utau) / det)))
  =
  dot3 N M Xhat {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
                    p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
                    p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |}
  + (- (1 / (2 * det)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)).
Proof.
  intros Hdd Hdt Htt uD utau det Hdet N M Xn Xnext Xhat Drift xi_step.
  unfold det in *.
  pose proof (eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step) as Hphase.
  rewrite Hphase.
  assert (Heq17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 0 0 Hdet).
  cbv zeta in Heq17.
  destruct Heq17 as [_ [_ Hhst]].
  rewrite Hhst.
  reflexivity.
Qed.
