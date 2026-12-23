From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0228_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_N : R) (Phi : Mat) (c : Vec) (i : nat),
    sumN S_cnt (fun s' : nat => gram_from_Phi N inv_N Phi i s' * c s')
    =
    inv_N * sumN N
      (fun j : nat =>
         Phi i j * sumN S_cnt (fun s' : nat => Phi s' j * c s')).
Proof.
  intros N S_cnt inv_N Phi c i.
  unfold gram_from_Phi.
  try unfold dot.
  transitivity
    (sumN S_cnt
       (fun s' : nat =>
          sumN N
            (fun j : nat =>
               inv_N * (Phi i j * Phi s' j) * c s'))).
  { apply sumN_ext.
    intros s' Hs'.
    try (replace (sumN N (fun j : nat => Phi s' j * Phi i j))
           with (sumN N (fun j : nat => Phi i j * Phi s' j))
           by (apply sumN_ext; intros j0 Hj0; ring)).
    transitivity (inv_N * sumN N (fun j : nat => Phi i j * Phi s' j) * c s').
    { ring. }
    symmetry.
    rewrite <- sumN_scale_l.
    rewrite <- sumN_scale_r.
    reflexivity. }
  rewrite (sumN_comm S_cnt N
    (fun s' j => inv_N * (Phi i j * Phi s' j) * c s')).
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  transitivity
    (sumN S_cnt
       (fun s' : nat => (inv_N * Phi i j) * (Phi s' j * c s'))).
  { apply sumN_ext.
    intros s' Hs'.
    ring. }
  rewrite sumN_scale_l.
  ring.
Qed.
