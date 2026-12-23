From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0164_ngq_step08_functional_measure_pushforward
  (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R)
  (z_next : nat -> Vec) (i k : nat)
  (Hdd Hdt Htt uD utau : R) :
  Hdd * Htt - Hdt ^ 2 <> 0 ->
  sumN Q wq = 1 ->
  (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  (- (1 / 2) *
     (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
   - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
     (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) /\
  (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
   utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
   (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
     (Hdd * Htt - Hdt ^ 2)) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
    sumN Q (fun q => wq q * z_next q i) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
    sumN Q (fun q => wq q * (z_next q i * z_next q k)).
Proof.
  intros Hdet Hw Hind.
  destruct (eq17_traj_2d_fourier_hst_completion_of_squares
              Hdd Hdt Htt uD utau 0 0 Hdet)
    as [H17a [H17b H17c]].
  destruct (eq46_functional_particle_pushforward_conservation
              Q S_cnt wq ind_state z_next i k Hw Hind)
    as [H46a [H46b H46c]].
  cbv zeta in H17c.
  repeat match goal with |- _ /\ _ => split end.
  - exact H17c.
  - field; repeat split; try lra; try nra; try assumption.
  - exact H46a.
  - exact H46b.
  - exact H46c.
Qed.
