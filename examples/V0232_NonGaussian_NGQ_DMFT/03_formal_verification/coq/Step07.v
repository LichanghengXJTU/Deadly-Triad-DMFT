From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0232_ngq_step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    inv_sN *
      sumN N (fun n =>
        Phi i n * (inv_sN * sumN Sdim (fun j => Phi j n * c j)))
    = sumN Sdim (fun j =>
        gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j).
Proof.
  intros N Sdim inv_sN Phi c i.
  unfold gram_from_Phi.
  assert (H1 :
    sumN N (fun n =>
      Phi i n * (inv_sN * sumN Sdim (fun j => Phi j n * c j)))
    = sumN N (fun n =>
      inv_sN * (Phi i n * sumN Sdim (fun j => Phi j n * c j)))).
  { apply sumN_ext; intros n Hn; ring. }
  rewrite H1, sumN_scale_l.
  replace
    (inv_sN *
      (inv_sN *
        sumN N (fun n =>
          Phi i n * sumN Sdim (fun j => Phi j n * c j))))
    with
    ((inv_sN * inv_sN) *
        sumN N (fun n =>
          Phi i n * sumN Sdim (fun j => Phi j n * c j)))
    by ring.
  assert (Hswap :
    sumN N (fun n =>
      Phi i n * sumN Sdim (fun j => Phi j n * c j))
    = sumN Sdim (fun j =>
        sumN N (fun n => Phi i n * (Phi j n * c j)))).
  { transitivity
      (sumN N (fun n =>
        sumN Sdim (fun j => Phi i n * (Phi j n * c j)))).
    - apply sumN_ext; intros n Hn.
      symmetry.
      apply sumN_scale_l.
    - apply sumN_comm. }
  assert (Hinner : forall j,
    sumN N (fun n => Phi i n * (Phi j n * c j))
    = (sumN N (fun n => Phi i n * Phi j n)) * c j).
  { intros j.
    transitivity
      (sumN N (fun n => (Phi i n * Phi j n) * c j)).
    - apply sumN_ext; intros n Hn; ring.
    - apply sumN_scale_r. }
  rewrite Hswap.
  assert (Hsum :
    sumN Sdim (fun j =>
      sumN N (fun n => Phi i n * (Phi j n * c j)))
    = sumN Sdim (fun j =>
        (sumN N (fun n => Phi i n * Phi j n)) * c j)).
  { apply sumN_ext; intros j Hj; apply Hinner. }
  rewrite Hsum.
  symmetry.
  transitivity
    (sumN Sdim (fun j =>
      (inv_sN * inv_sN) *
        ((sumN N (fun n => Phi i n * Phi j n)) * c j))).
  - apply sumN_ext; intros j Hj; ring.
  - apply sumN_scale_l.
Qed.
