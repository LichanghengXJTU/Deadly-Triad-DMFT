From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0234_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN inv_N : R) (Phi : Mat) (w c : Vec) (s : nat),
    inv_sN <> 0 ->
    inv_N = inv_sN * inv_sN ->
    (forall (j : nat), (j < N)%nat ->
      sumN S_cnt (fun s' => Phi s' j * c s') = (1 / inv_sN) * w j) ->
    sumN S_cnt (fun s' => gram_from_Phi N inv_N Phi s s' * c s') =
      inv_sN * sumN N (fun j => Phi s j * w j).
Proof.
  intros N S_cnt inv_sN inv_N Phi w c s Hinv Hsq Hdual.
  unfold gram_from_Phi; try unfold dot.
  assert (Hstep : forall s', (s' < S_cnt)%nat ->
    (inv_N * sumN N (fun j => Phi s j * Phi s' j)) * c s' =
    inv_N * sumN N (fun j => Phi s j * Phi s' j * c s')).
  { intros s' Hs'. rewrite (sumN_scale_r N (c s') (fun j => Phi s j * Phi s' j)). ring. }
  rewrite (sumN_ext S_cnt
    (fun s' => (inv_N * sumN N (fun j => Phi s j * Phi s' j)) * c s')
    (fun s' => inv_N * sumN N (fun j => Phi s j * Phi s' j * c s'))
    Hstep).
  rewrite (sumN_scale_l S_cnt inv_N (fun s' => sumN N (fun j => Phi s j * Phi s' j * c s'))).
  rewrite (sumN_comm S_cnt N (fun s' j => Phi s j * Phi s' j * c s')).
  assert (H2 : forall j, (j < N)%nat ->
    sumN S_cnt (fun s' => Phi s j * Phi s' j * c s') =
    Phi s j * ((1 / inv_sN) * w j)).
  { intros j Hj.
    assert (Hext : sumN S_cnt (fun s' => Phi s j * Phi s' j * c s') =
      sumN S_cnt (fun s' => Phi s j * (Phi s' j * c s'))).
    { apply sumN_ext. intros s' Hs'. ring. }
    rewrite Hext.
    rewrite (sumN_scale_l S_cnt (Phi s j) (fun s' => Phi s' j * c s')).
    rewrite (Hdual j Hj).
    reflexivity. }
  rewrite (sumN_ext N
    (fun j => sumN S_cnt (fun s' => Phi s j * Phi s' j * c s'))
    (fun j => Phi s j * ((1 / inv_sN) * w j))
    H2).
  assert (H3 : forall j, (j < N)%nat ->
    Phi s j * ((1 / inv_sN) * w j) =
    (1 / inv_sN) * (Phi s j * w j)).
  { intros j Hj. field; exact Hinv. }
  rewrite (sumN_ext N
    (fun j => Phi s j * ((1 / inv_sN) * w j))
    (fun j => (1 / inv_sN) * (Phi s j * w j))
    H3).
  rewrite (sumN_scale_l N (1 / inv_sN) (fun j => Phi s j * w j)).
  rewrite Hsq.
  field; exact Hinv.
Qed.
