From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Sampling I, critic learned, actor learned. Finite algebra under the stated closure. *)
Theorem v0214_step08_dual_hst_and_langevin_grouping :
    (forall (Hdd Hdt Htt uD utau yD ytau : R),
    let detH := Hdd * Htt - Hdt^2 in
  detH <> 0 ->
  let aD   := ( Htt * uD - Hdt * utau) / detH in
  let atau := (-Hdt * uD + Hdd * utau) / detH in
  (* Real part of -(1/2)*(y - i*a)^T H (y - i*a) - (1/2)*u^T H^{-1} u:
     Note (y - i*a)^2 = (y^2 - a^2) - 2*i*y*a, so Re[(y-ia)^T H (y-ia)] = y^T H y - a^T H a *)
  (- (1 / 2) * ((Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2)
                - (Hdd * aD^2 + 2 * Hdt * aD * atau + Htt * atau^2))
   - (1 / 2) * (uD * aD + utau * atau) =
   - (1 / 2) * (Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2))
  /\
  (* Imaginary part of -(1/2)*(y - i*a)^T H (y - i*a):
     Im[-(1/2)*(y - i*a)^T H (y - i*a)] = y^T H a = yD * uD + ytau * utau! *)
  (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
   yD * uD + ytau * utau)
  /\
  (* Explicit 2D Gaussian quadratic exponent -(1/2)*u^T H^{-1} u: *)
  (- (1 / 2) * (uD * aD + utau * atau) =
   - (1 / (2 * detH)) * (Htt * uD^2 - 2 * Hdt * uD * utau + Hdd * utau^2))) /\
    (forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
    dot4 N M D4 Xhat
    {| p4_w   := fun j => p4_w Xnext j - p4_w Xn j;
       p4_pi  := fun j => p4_pi Xnext j - p4_pi Xn j;
       p4_mu  := fun j => p4_mu Xnext j - p4_mu Xn j;
       p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
  - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
  dot4 N M D4 Xhat
    {| p4_w   := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
       p4_pi  := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
       p4_mu  := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
       p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}) /\
    (forall (piField muField piMean muMean : R),
      ((muField - piField) - (muMean - piMean)) ^ 2 =
      (piField - piMean) ^ 2 + (muField - muMean) ^ 2 -
      2 * (piField - piMean) * (muField - muMean)) /\
    (forall (sampleReward gamma vNext v vNextMean vMean gap gapMean : R),
      ((sampleReward + gamma * vNext - v) - (sampleReward + gamma * vNextMean - vMean)) * (gap - gapMean) =
      gamma * (vNext - vNextMean) * (gap - gapMean) - (v - vMean) * (gap - gapMean)) /\
    (forall (B : nat) (g h mG mH : Vec) (invB : R),
      (invB * sumN B (fun b => g b - mG b)) * (invB * sumN B (fun c => h c - mH c)) =
      invB ^ 2 * sumN B (fun b => sumN B (fun c => (g b - mG b) * (h c - mH c)))) /\
    (forall (pi mu etaPi lam Gpi : R),
      (pi + etaPi * lam * (mu - pi)) + Gpi = (1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi) /\
    (forall (pi mu etaMu : R), mu + etaMu * (pi - mu) = etaMu * pi + (1 - etaMu) * mu).
Proof.
  split. { exact eq17_traj_2d_fourier_hst_completion_of_squares. }
  split. { exact eq42_post_hst_4sec_phase_grouping. }
  split. { intros; ring. }
  split. { intros; ring. }
  split. { intros; rewrite <- sumN_mul_prod; ring. }
  split. { intros; ring. }
  intros; ring.
Qed.
