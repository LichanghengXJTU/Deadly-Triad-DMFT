From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0055_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (w c_w : Vec),
    (forall n : nat,
       w n = inv_sN * sumN S_cnt (fun j : nat => Phi j n * c_w j)) ->
    forall i : nat,
      inv_sN * sumN N (fun n : nat => Phi i n * w n) =
      sumN S_cnt
        (fun j : nat => gram_from_Phi N (inv_sN * inv_sN) Phi i j * c_w j).
Proof.
  intros N S_cnt inv_sN Phi w c_w Hw i.
  assert (Hw_ext :
    sumN N (fun n : nat => Phi i n * w n) =
    sumN N
      (fun n : nat =>
         Phi i n *
         (inv_sN * sumN S_cnt (fun j : nat => Phi j n * c_w j)))).
  { apply sumN_ext.
    intros n _.
    rewrite (Hw n).
    reflexivity. }
  rewrite Hw_ext.

  assert (HinnerSum :
    sumN N
      (fun n : nat =>
         Phi i n *
         (inv_sN * sumN S_cnt (fun j : nat => Phi j n * c_w j))) =
    inv_sN *
    sumN N
      (fun n : nat =>
         Phi i n * sumN S_cnt (fun j : nat => Phi j n * c_w j))).
  { transitivity
      (sumN N
         (fun n : nat =>
            inv_sN *
            (Phi i n * sumN S_cnt (fun j : nat => Phi j n * c_w j)))).
    - apply sumN_ext.
      intros n _.
      ring.
    - apply sumN_scale_l. }
  rewrite HinnerSum.
  replace
    (inv_sN *
       (inv_sN *
        sumN N
          (fun n : nat =>
             Phi i n * sumN S_cnt (fun j : nat => Phi j n * c_w j))))
    with
    ((inv_sN * inv_sN) *
       sumN N
         (fun n : nat =>
            Phi i n * sumN S_cnt (fun j : nat => Phi j n * c_w j)))
    by ring.

  assert (Hdouble :
    sumN N
      (fun n : nat =>
         Phi i n * sumN S_cnt (fun j : nat => Phi j n * c_w j)) =
    sumN N
      (fun n : nat =>
         sumN S_cnt (fun j : nat => Phi i n * (Phi j n * c_w j)))).
  { apply sumN_ext.
    intros n _.
    symmetry.
    apply sumN_scale_l. }
  rewrite Hdouble.
  rewrite (sumN_comm N S_cnt (fun n j : nat => Phi i n * (Phi j n * c_w j))).

  assert (Hcf :
    sumN S_cnt
      (fun j : nat =>
         sumN N (fun n : nat => Phi i n * (Phi j n * c_w j))) =
    sumN S_cnt
      (fun j : nat =>
         (sumN N (fun n : nat => Phi i n * Phi j n)) * c_w j)).
  { apply sumN_ext.
    intros j _.
    transitivity
      (sumN N (fun n : nat => (Phi i n * Phi j n) * c_w j)).
    - apply sumN_ext.
      intros n _.
      ring.
    - apply sumN_scale_r. }
  rewrite Hcf.

  transitivity
    (sumN S_cnt
       (fun j : nat =>
          (inv_sN * inv_sN) *
          ((sumN N (fun n : nat => Phi i n * Phi j n)) * c_w j))).
  { symmetry.
    apply sumN_scale_l. }
  apply sumN_ext.
  intros j _.
  unfold gram_from_Phi.
  ring.
Qed.
