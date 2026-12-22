From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0106_ngq_step08_functional_measure_pushforward :
  forall (Hdd Hdt Htt uD utau yD ytau : R),
  Hdd * Htt - Hdt ^ 2 <> 0 ->
  forall (P4 : Param4) (Q S_cnt : nat)
         (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat),
  sumN Q (p4_w P4) = 1 ->
  (forall q : nat, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  (
    let detH := Hdd * Htt - Hdt ^ 2 in
    let aD := (Htt * uD - Hdt * utau) / detH in
    let atau := (- Hdt * uD + Hdd * utau) / detH in
    ((- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                    - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau)
       = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
      /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
        = yD * uD + ytau * utau)
      /\
      (- (1 / 2) * (uD * aD + utau * atau)
        = - (1 / (2 * detH)) *
            (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
  ) /\
  (
    sumN S_cnt (fun s => sumN Q (fun q => p4_w P4 q * ind_state q s)) = 1
    /\
    sumN S_cnt (fun s => sumN Q (fun q => p4_w P4 q * ind_state q s * z_next q i))
      = sumN Q (fun q => p4_w P4 q * z_next q i)
    /\
    sumN S_cnt (fun s => sumN Q (fun q => p4_w P4 q * ind_state q s * (z_next q i * z_next q k)))
      = sumN Q (fun q => p4_w P4 q * (z_next q i * z_next q k))
  ).
Proof.
  intros Hdd Hdt Htt uD utau yD ytau Hdet P4 Q S_cnt ind_state z_next i k Hw Hind.
  split.
  - exact (eq17_traj_2d_fourier_hst_completion_of_squares
             Hdd Hdt Htt uD utau yD ytau Hdet).
  - exact (eq46_functional_particle_pushforward_conservation
             Q S_cnt (p4_w P4) ind_state z_next i k Hw Hind).
Qed.
