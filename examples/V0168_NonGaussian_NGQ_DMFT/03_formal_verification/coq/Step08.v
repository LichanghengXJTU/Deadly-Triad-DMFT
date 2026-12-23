From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0168_ngq_step08_functional_measure_pushforward :
  forall (Q S_cnt : nat) (p : Param4)
         (Hdd Hdt Htt uD utau yD ytau : R)
         (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat),
    sumN Q (p4_w p) = 1 ->
    sumN Q (p4_pi p) = 1 ->
    sumN Q (p4_mu p) = 1 ->
    sumN Q (p4_aux p) = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                  (Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2 +
                   2 * Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) *
                   ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
                   Htt * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2)) -
       (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                  utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
     - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
     Hdt * (yD * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
            ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
     Htt * ytau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
     yD * uD + ytau * utau) /\
    (- (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                 utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
     - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
   /\
   (sumN S_cnt (fun s => sumN Q (fun q => p4_w p q * ind_state q s)) = 1 /\
    sumN S_cnt (fun s => sumN Q (fun q => p4_w p q * ind_state q s * z_next q i)) =
      sumN Q (fun q => p4_w p q * z_next q i) /\
    sumN S_cnt (fun s => sumN Q (fun q => p4_w p q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => p4_w p q * (z_next q i * z_next q k))).
Proof.
  intros Q S_cnt p Hdd Hdt Htt uD utau yD ytau ind_state z_next i k Hw Hpi Hmu Haux Hind Hdet_nonzero.
  pose proof (eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau Hdet_nonzero) as H17.
  cbv zeta in H17.
  destruct H17 as [H17a [H17b H17c]].
  pose proof (eq46_functional_particle_pushforward_conservation Q S_cnt (p4_w p) ind_state z_next i k Hw Hind) as H46.
  destruct H46 as [H46a [H46b H46c]].
  exact (conj H17a (conj H17b (conj H17c (conj H46a (conj H46b H46c))))).
Qed.
