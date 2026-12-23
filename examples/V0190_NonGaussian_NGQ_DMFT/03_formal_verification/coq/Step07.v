From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0190_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (s : nat),
    inv_sN * sumN N
      (fun j => Phi s j *
        (inv_sN * sumN S_cnt (fun s' => Phi s' j * cw s')))
    =
    sumN S_cnt
      (fun s' => gram_from_Phi N (inv_sN * inv_sN) Phi s s' * cw s').
Proof.
  intros N S_cnt inv_sN Phi cw s.
  assert (Hinner1 :
    sumN N (fun j => Phi s j *
      (inv_sN * sumN S_cnt (fun s' => Phi s' j * cw s')))
    =
    sumN N (fun j => inv_sN *
      (Phi s j * sumN S_cnt (fun s' => Phi s' j * cw s')))).
  { apply sumN_ext. intros j Hj. ring. }
  assert (Hinner2 :
    sumN N (fun j =>
      Phi s j * sumN S_cnt (fun s' => Phi s' j * cw s'))
    =
    sumN N (fun j =>
      sumN S_cnt (fun s' => Phi s j * Phi s' j * cw s'))).
  { apply sumN_ext. intros j Hj.
    rewrite <- (sumN_scale_l S_cnt (Phi s j)
      (fun s' => Phi s' j * cw s')).
    apply sumN_ext. intros s' Hs'. ring. }
  assert (HL :
    inv_sN * sumN N (fun j => Phi s j *
      (inv_sN * sumN S_cnt (fun s' => Phi s' j * cw s')))
    =
    (inv_sN * inv_sN) *
      sumN N (fun j =>
        sumN S_cnt (fun s' => Phi s j * Phi s' j * cw s'))).
  { rewrite Hinner1.
    rewrite (sumN_scale_l N inv_sN
      (fun j => Phi s j * sumN S_cnt (fun s' => Phi s' j * cw s'))).
    rewrite Hinner2.
    ring. }
  rewrite HL.
  rewrite (sumN_comm N S_cnt
    (fun j s' => Phi s j * Phi s' j * cw s')).
  assert (H3 : forall s',
    sumN N (fun j => Phi s j * Phi s' j * cw s')
    =
    sumN N (fun j => Phi s j * Phi s' j) * cw s').
  { intro s'.
    rewrite (sumN_scale_r N (cw s') (fun j => Phi s j * Phi s' j)).
    reflexivity. }
  rewrite (sumN_ext S_cnt
    (fun s' => sumN N (fun j => Phi s j * Phi s' j * cw s'))
    (fun s' => sumN N (fun j => Phi s j * Phi s' j) * cw s')
    (fun s' Hs' => H3 s')).
  rewrite <- (sumN_scale_l S_cnt (inv_sN * inv_sN)
    (fun s' => sumN N (fun j => Phi s j * Phi s' j) * cw s')).
  unfold gram_from_Phi.
  apply sumN_ext. intros s' Hs'. ring.
Qed.
