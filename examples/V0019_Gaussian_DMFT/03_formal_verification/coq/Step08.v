From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step08_padd (A B : Param3) : Param3 :=
  mkParam3
    (fun j => p_w A j + p_w B j)
    (fun j => p_pi A j + p_pi B j)
    (fun j => p_mu A j + p_mu B j).

Definition step08_psub (A B : Param3) : Param3 :=
  mkParam3
    (fun j => p_w A j - p_w B j)
    (fun j => p_pi A j - p_pi B j)
    (fun j => p_mu A j - p_mu B j).

Local Lemma step08_sum_mul_add :
  forall (n : nat) (c f g : nat -> R),
    sumN n (fun j => c j * (f j + g j)) =
    sumN n (fun j => c j * f j) + sumN n (fun j => c j * g j).
Proof.
  intros n c f g.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros i Hi.
  ring.
Qed.

Local Lemma step08_sum_mul_sub :
  forall (n : nat) (c f g : nat -> R),
    sumN n (fun j => c j * (f j - g j)) =
    sumN n (fun j => c j * f j) - sumN n (fun j => c j * g j).
Proof.
  intros n c f g.
  rewrite <- sumN_minus.
  apply sumN_ext.
  intros i Hi.
  ring.
Qed.

Local Lemma step08_dot3_add :
  forall N M (X A B : Param3),
    dot3 N M X (step08_padd A B) =
    dot3 N M X A + dot3 N M X B.
Proof.
  intros N M X A B.
  destruct X as [Xw Xpi Xmu].
  destruct A as [Aw Api Amu].
  destruct B as [Bw Bpi Bmu].
  unfold dot3, step08_padd, dot; cbn.
  repeat rewrite step08_sum_mul_add.
  ring.
Qed.

Local Lemma step08_dot3_sub :
  forall N M (X A B : Param3),
    dot3 N M X (step08_psub A B) =
    dot3 N M X A - dot3 N M X B.
Proof.
  intros N M X A B.
  destruct X as [Xw Xpi Xmu].
  destruct A as [Aw Api Amu].
  destruct B as [Bw Bpi Bmu].
  unfold dot3, step08_psub, dot; cbn.
  repeat rewrite step08_sum_mul_sub.
  ring.
Qed.

Theorem v0019_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R) (N M : nat)
         (Xn Xnext Xhat Drift xi_step : Param3),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (((Htt / (Hdd * Htt - Hdt ^ 2)) * uD * uD
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * uD * utau
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * utau * uD
       + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau * utau)
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
        / (Hdd * Htt - Hdt ^ 2))
    /\
    (dot3 N M Xhat (step08_psub Xnext Xn)
       - dot3 N M Xhat Drift
       - dot3 N M Xhat xi_step
      = dot3 N M Xhat
          (step08_psub Xnext
             (step08_padd Xn (step08_padd Drift xi_step)))).
Proof.
  intros Hdd Hdt Htt uD utau N M Xn Xnext Xhat Drift xi_step Hdet.
  split.
  - field; try assumption; try lra; try nra.
  - repeat rewrite step08_dot3_sub.
    repeat rewrite step08_dot3_add.
    ring.
Qed.
