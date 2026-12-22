From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0061_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN inv_N : R) (Phi : Mat) (c : Vec) (i : nat),
    inv_sN * inv_sN = inv_N ->
    inv_sN * sumN N
      (fun k => Phi i k *
        (inv_sN * sumN S_cnt (fun j => Phi j k * c j)))
    = sumN S_cnt
        (fun j => gram_from_Phi N inv_N Phi i j * c j).
Proof.
  intros N S_cnt inv_sN inv_N Phi c i Hsq.
  unfold gram_from_Phi.
  assert (Hinner : forall k : nat,
            Phi i k * (inv_sN * sumN S_cnt (fun j => Phi j k * c j))
            = inv_sN * sumN S_cnt (fun j => Phi i k * (Phi j k * c j))).
  { intro k.
    rewrite (sumN_scale_l S_cnt (Phi i k) (fun j => Phi j k * c j)).
    ring. }
  assert (Hsum_inner :
            sumN N
              (fun k => Phi i k *
                (inv_sN * sumN S_cnt (fun j => Phi j k * c j)))
            = sumN N
                (fun k => inv_sN * sumN S_cnt
                  (fun j => Phi i k * (Phi j k * c j)))).
  { apply sumN_ext. intros k Hk. apply Hinner. }
  rewrite Hsum_inner.
  rewrite (sumN_scale_l N inv_sN
             (fun k => sumN S_cnt (fun j => Phi i k * (Phi j k * c j)))).
  replace (inv_sN *
             (inv_sN * sumN N
                (fun k => sumN S_cnt
                   (fun j => Phi i k * (Phi j k * c j)))))
    with ((inv_sN * inv_sN) *
            sumN N
              (fun k => sumN S_cnt
                 (fun j => Phi i k * (Phi j k * c j)))) by ring.
  rewrite Hsq.
  rewrite (sumN_comm N S_cnt
             (fun k j => Phi i k * (Phi j k * c j))).
  assert (Hprod : forall j : nat,
            sumN N (fun k => Phi i k * (Phi j k * c j))
            = (sumN N (fun k => Phi i k * Phi j k)) * c j).
  { intro j.
    rewrite <- (sumN_scale_r N (c j) (fun k => Phi i k * Phi j k)).
    apply sumN_ext. intros k Hk. ring. }
  rewrite <- (sumN_scale_l S_cnt inv_N
               (fun j => sumN N (fun k => Phi i k * (Phi j k * c j)))).
  apply sumN_ext. intros j Hj.
  rewrite (Hprod j).
  ring.
Qed.
