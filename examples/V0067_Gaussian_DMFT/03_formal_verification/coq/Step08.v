From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step08_vec2 (a b : R) : Vec :=
  fun i : nat =>
    match i with
    | O => a
    | S _ => b
    end.

Definition step08_cinv2 (Hdd Hdt Htt : R) : Mat :=
  fun i j : nat =>
    match i, j with
    | O, O => Htt / (Hdd * Htt - Hdt ^ 2)
    | O, S O => - Hdt / (Hdd * Htt - Hdt ^ 2)
    | S O, O => - Hdt / (Hdd * Htt - Hdt ^ 2)
    | S O, S O => Hdd / (Hdd * Htt - Hdt ^ 2)
    | _, _ => 0
    end.

Lemma step08_sumN_lin4 :
  forall (n : nat) (a b c d e : Vec),
    sumN n (fun i => a i * (b i - (c i + d i + e i)))
    = sumN n (fun i => a i * b i)
      - sumN n (fun i => a i * c i)
      - sumN n (fun i => a i * d i)
      - sumN n (fun i => a i * e i).
Proof.
  intros n a b c d e.
  assert (Hext :
    sumN n (fun i => a i * (b i - (c i + d i + e i)))
    = sumN n (fun i => a i * b i - a i * c i - a i * d i - a i * e i)).
  { apply sumN_ext; intros i Hi; ring. }
  rewrite Hext.
  repeat rewrite sumN_minus.
  ring.
Qed.

Theorem v0067_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
      (dot 2 (step08_vec2 uD utau)
          (fun i => sumN 2 (fun j =>
              step08_cinv2 Hdd Hdt Htt i j * step08_vec2 uD utau j))
       = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
      /\
      (dot3 N M Xhat
          (mkParam3
            (fun i => p_w Xnext i - (p_w Xn i + p_w Drift i + p_w xi_step i))
            (fun i => p_pi Xnext i - (p_pi Xn i + p_pi Drift i + p_pi xi_step i))
            (fun i => p_mu Xnext i - (p_mu Xn i + p_mu Drift i + p_mu xi_step i)))
       = dot3 N M Xhat Xnext - dot3 N M Xhat Xn
         - dot3 N M Xhat Drift - dot3 N M Xhat xi_step).
Proof.
  intros Hdd Hdt Htt uD utau Hdet N M Xn Xnext Xhat Drift xi_step.
  pose proof
    (eq17_traj_2d_fourier_hst_completion_of_squares
       Hdd Hdt Htt uD utau 0 0 Hdet) as _H17.
  pose proof
    (eq19_post_hst_linear_response_phase_grouping
       N M Xn Xnext Xhat Drift xi_step) as _H19.
  split.
  - unfold dot, step08_vec2, step08_cinv2.
    cbn [sumN].
    field; repeat split; try lra; try nra; try assumption.
  - unfold dot3; try unfold dot; simpl.
    rewrite (step08_sumN_lin4 N (p_w Xhat)
                (fun i => p_w Xnext i)
                (fun i => p_w Xn i)
                (fun i => p_w Drift i)
                (fun i => p_w xi_step i)).
    rewrite (step08_sumN_lin4 M (p_pi Xhat)
                (fun i => p_pi Xnext i)
                (fun i => p_pi Xn i)
                (fun i => p_pi Drift i)
                (fun i => p_pi xi_step i)).
    rewrite (step08_sumN_lin4 M (p_mu Xhat)
                (fun i => p_mu Xnext i)
                (fun i => p_mu Xn i)
                (fun i => p_mu Drift i)
                (fun i => p_mu xi_step i)).
    ring.
Qed.
