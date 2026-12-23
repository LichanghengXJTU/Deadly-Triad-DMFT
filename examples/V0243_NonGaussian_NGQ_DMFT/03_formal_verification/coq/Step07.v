From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0243_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec),
    (forall i j : nat,
      gram_from_Phi N (inv_sN * inv_sN) Phi i j
      = (inv_sN * inv_sN) * sumN N (fun k : nat => Phi k i * Phi k j)) ->
    sumN S_cnt (fun i : nat =>
      c i * sumN S_cnt (fun j : nat =>
        gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j))
    = (inv_sN * inv_sN) * sumN N (fun k : nat =>
        (sumN S_cnt (fun i : nat => Phi k i * c i)) ^ 2).
Proof.
  intros N S_cnt inv_sN Phi c Hgram.
  assert (Hinner : forall i : nat,
    sumN S_cnt (fun j : nat =>
      gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j)
    = (inv_sN * inv_sN) * sumN N (fun k : nat =>
        Phi k i * sumN S_cnt (fun j : nat => Phi k j * c j))).
  { intro i.
    transitivity (sumN S_cnt (fun j : nat =>
      ((inv_sN * inv_sN) * sumN N (fun k : nat => Phi k i * Phi k j)) * c j)).
    - apply sumN_ext; intros j Hj.
      rewrite Hgram.
      reflexivity.
    - transitivity (sumN S_cnt (fun j : nat =>
        sumN N (fun k : nat => (inv_sN * inv_sN) * (Phi k i * Phi k j) * c j))).
      + apply sumN_ext; intros j Hj.
        rewrite <- sumN_scale_l.
        rewrite <- sumN_scale_r.
        apply sumN_ext; intros k Hk.
        ring.
      + rewrite sumN_comm.
        transitivity (sumN N (fun k : nat =>
          (inv_sN * inv_sN) * Phi k i *
            sumN S_cnt (fun j : nat => Phi k j * c j))).
        * apply sumN_ext; intros k Hk.
          rewrite <- sumN_scale_l.
          apply sumN_ext; intros j Hj.
          ring.
        * rewrite <- sumN_scale_l.
          apply sumN_ext; intros k Hk.
          ring.
  }
  transitivity (sumN S_cnt (fun i : nat =>
    c i * ((inv_sN * inv_sN) * sumN N (fun k : nat =>
      Phi k i * sumN S_cnt (fun j : nat => Phi k j * c j))))).
  - apply sumN_ext; intros i Hi.
    rewrite Hinner.
    reflexivity.
  - transitivity (sumN S_cnt (fun i : nat =>
      sumN N (fun k : nat =>
        c i * ((inv_sN * inv_sN) * Phi k i *
          sumN S_cnt (fun j : nat => Phi k j * c j))))).
    + apply sumN_ext; intros i Hi.
      rewrite <- sumN_scale_l.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros k Hk.
      ring.
    + rewrite sumN_comm.
      transitivity (sumN N (fun k : nat =>
        (inv_sN * inv_sN) *
          (sumN S_cnt (fun i : nat => Phi k i * c i)) ^ 2)).
      * apply sumN_ext; intros k Hk.
        transitivity (sumN S_cnt (fun i : nat =>
          (Phi k i * c i) *
            ((inv_sN * inv_sN) *
              sumN S_cnt (fun j : nat => Phi k j * c j)))).
        -- apply sumN_ext; intros i Hi.
           ring.
        -- rewrite sumN_scale_r.
           change (sumN S_cnt (fun j : nat => Phi k j * c j))
             with (sumN S_cnt (fun i : nat => Phi k i * c i)).
           ring.
      * apply sumN_scale_l.
Qed.
