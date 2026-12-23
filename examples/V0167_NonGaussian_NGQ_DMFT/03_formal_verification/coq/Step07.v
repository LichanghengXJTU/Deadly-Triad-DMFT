From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0167_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_N : R) (Phi : Mat) (c : Vec),
    inv_N * sumN N
      (fun q : nat =>
         (sumN S_cnt (fun i : nat => Phi i q * c i)) *
         (sumN S_cnt (fun j : nat => Phi j q * c j)))
    =
    sumN S_cnt
      (fun i : nat =>
         sumN S_cnt
           (fun j : nat =>
              c i * c j * gram_from_Phi N inv_N Phi i j)).
Proof.
  intros N S_cnt inv_N Phi c.
  assert (Hprod : forall q : nat,
    (sumN S_cnt (fun i : nat => Phi i q * c i)) *
    (sumN S_cnt (fun j : nat => Phi j q * c j))
    =
    sumN S_cnt
      (fun i : nat =>
         sumN S_cnt
           (fun j : nat =>
              (Phi i q * c i) * (Phi j q * c j)))).
  { intros q.
    rewrite <- (sumN_scale_r S_cnt
                  (sumN S_cnt (fun j : nat => Phi j q * c j))
                  (fun i : nat => Phi i q * c i)).
    apply sumN_ext.
    intros i Hi.
    rewrite <- (sumN_scale_l S_cnt (Phi i q * c i)
                  (fun j : nat => Phi j q * c j)).
    reflexivity. }
  assert (Hre1 :
    sumN N
      (fun q : nat =>
         (sumN S_cnt (fun i : nat => Phi i q * c i)) *
         (sumN S_cnt (fun j : nat => Phi j q * c j)))
    =
    sumN N
      (fun q : nat =>
         sumN S_cnt
           (fun i : nat =>
              sumN S_cnt
                (fun j : nat =>
                   (Phi i q * c i) * (Phi j q * c j))))).
  { apply sumN_ext. intros q Hq. apply Hprod. }
  rewrite Hre1.
  rewrite <- (sumN_scale_l N inv_N
                (fun q : nat =>
                   sumN S_cnt
                     (fun i : nat =>
                        sumN S_cnt
                          (fun j : nat =>
                             (Phi i q * c i) * (Phi j q * c j))))).
  assert (Hpush : forall q : nat,
    inv_N *
    sumN S_cnt
      (fun i : nat =>
         sumN S_cnt
           (fun j : nat =>
              (Phi i q * c i) * (Phi j q * c j)))
    =
    sumN S_cnt
      (fun i : nat =>
         sumN S_cnt
           (fun j : nat =>
              inv_N * ((Phi i q * c i) * (Phi j q * c j))))).
  { intros q.
    rewrite <- (sumN_scale_l S_cnt inv_N
                  (fun i : nat =>
                     sumN S_cnt
                       (fun j : nat =>
                          (Phi i q * c i) * (Phi j q * c j)))).
    apply sumN_ext.
    intros i Hi.
    rewrite <- (sumN_scale_l S_cnt inv_N
                  (fun j : nat =>
                     (Phi i q * c i) * (Phi j q * c j))).
    reflexivity. }
  assert (Hre2 :
    sumN N
      (fun q : nat =>
         inv_N *
         sumN S_cnt
           (fun i : nat =>
              sumN S_cnt
                (fun j : nat =>
                   (Phi i q * c i) * (Phi j q * c j))))
    =
    sumN N
      (fun q : nat =>
         sumN S_cnt
           (fun i : nat =>
              sumN S_cnt
                (fun j : nat =>
                   inv_N * ((Phi i q * c i) * (Phi j q * c j)))))).
  { apply sumN_ext. intros q Hq. apply Hpush. }
  rewrite Hre2.
  rewrite (sumN_comm N S_cnt
             (fun (q i : nat) =>
                sumN S_cnt
                  (fun j : nat =>
                     inv_N * ((Phi i q * c i) * (Phi j q * c j))))).
  apply sumN_ext.
  intros i Hi.
  rewrite (sumN_comm N S_cnt
             (fun (q j : nat) =>
                inv_N * ((Phi i q * c i) * (Phi j q * c j)))).
  apply sumN_ext.
  intros j Hj.
  unfold gram_from_Phi.
  rewrite <- (sumN_scale_l N inv_N
                (fun q : nat => Phi i q * Phi j q)).
  rewrite <- (sumN_scale_l N (c i * c j)
                (fun q : nat => inv_N * (Phi i q * Phi j q))).
  apply sumN_ext.
  intros q Hq.
  ring.
Qed.
