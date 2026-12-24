From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Sampling M, critic learned, actor trace. Finite algebra under the stated closure. *)
Theorem v0238_ngq_step08_functional_measure_pushforward :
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
    (forall (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat),
    sumN Q wq = 1 ->
  (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
    sumN Q (fun q => wq q * z_next q i) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
    sumN Q (fun q => wq q * (z_next q i * z_next q k))) /\
    (forall (interestNext gamma rho F : R),
       (interestNext + gamma * rho * F) ^ 2 =
       interestNext ^ 2 + 2 * interestNext * gamma * rho * F + (gamma * rho) ^ 2 * F ^ 2) /\
    (forall (iNext iAfter gamma rhoCurrent rhoNext F : R),
       iAfter + gamma * rhoNext * (iNext + gamma * rhoCurrent * F) =
       iAfter + gamma * rhoNext * iNext + gamma ^ 2 * rhoNext * rhoCurrent * F).
Proof.
  split. { exact eq17_traj_2d_fourier_hst_completion_of_squares. }
  split. { exact eq46_functional_particle_pushforward_conservation. }
  split. { intros; ring. }
  intros; ring.
Qed.
