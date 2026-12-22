From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0101_ngq_step07_kernel_span_projection :
  forall (N D : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    inv_sN *
      sumN D
        (fun k : nat =>
          Phi i k *
          (inv_sN * sumN N (fun n : nat => Phi n k * c n)))
    =
    sumN N
      (fun n : nat =>
        gram_from_Phi D (inv_sN * inv_sN) Phi i n * c n).
Proof.
  intros N D inv_sN Phi c i.
  unfold gram_from_Phi.

  transitivity
    (sumN D
      (fun k : nat =>
        inv_sN *
        (Phi i k *
         (inv_sN * sumN N (fun n : nat => Phi n k * c n))))).
  { rewrite <- (sumN_scale_l D inv_sN
       (fun k : nat =>
          Phi i k *
          (inv_sN * sumN N (fun n : nat => Phi n k * c n)))).
    reflexivity. }

  transitivity
    (sumN D
      (fun k : nat =>
        (inv_sN * inv_sN) *
        (Phi i k * sumN N (fun n : nat => Phi n k * c n)))).
  { apply sumN_ext; intros k Hk; ring. }

  transitivity
    (sumN D
      (fun k : nat =>
        sumN N
          (fun n : nat =>
            (inv_sN * inv_sN) *
            (Phi i k * (Phi n k * c n))))).
  { apply sumN_ext; intros k Hk.
    transitivity
      (((inv_sN * inv_sN) * Phi i k) *
       sumN N (fun n : nat => Phi n k * c n)).
    { ring. }
    rewrite <- (sumN_scale_l N ((inv_sN * inv_sN) * Phi i k)
       (fun n : nat => Phi n k * c n)).
    apply sumN_ext; intros n Hn; ring. }

  rewrite (sumN_comm D N
    (fun k n : nat =>
       (inv_sN * inv_sN) * (Phi i k * (Phi n k * c n)))).

  apply sumN_ext; intros n Hn.
  transitivity
    (sumN D
      (fun k : nat =>
        ((inv_sN * inv_sN) * (Phi i k * Phi n k)) * c n)).
  { apply sumN_ext; intros k Hk; ring. }
  rewrite (sumN_scale_r D (c n)
    (fun k : nat => (inv_sN * inv_sN) * (Phi i k * Phi n k))).
  rewrite (sumN_scale_l D (inv_sN * inv_sN)
    (fun k : nat => Phi i k * Phi n k)).
  reflexivity.
Qed.
