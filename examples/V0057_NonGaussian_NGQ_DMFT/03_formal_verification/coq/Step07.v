From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0057_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_N : R) (Phi : Mat) (c : Vec) (s : nat),
    (forall (s1 s2 : nat),
       gram_from_Phi N inv_N Phi s1 s2
       = inv_N * sumN N (fun j => Phi j s1 * Phi j s2)) ->
    sumN S_cnt (fun s' => gram_from_Phi N inv_N Phi s s' * c s')
    = inv_N * sumN N
        (fun j => Phi j s * sumN S_cnt (fun s' => Phi j s' * c s')).
Proof.
  intros N S_cnt inv_N Phi c s Hgram.
  transitivity
    (sumN S_cnt
       (fun s' => (inv_N * sumN N (fun j => Phi j s * Phi j s')) * c s')).
  { apply sumN_ext. intros s' Hs'. rewrite (Hgram s s'). reflexivity. }
  transitivity
    (sumN S_cnt
       (fun s' => inv_N * (sumN N (fun j => Phi j s * Phi j s') * c s'))).
  { apply sumN_ext. intros s' Hs'. ring. }
  rewrite sumN_scale_l.
  assert (Hswap :
    sumN S_cnt
      (fun s' => (sumN N (fun j => Phi j s * Phi j s')) * c s')
    = sumN N
        (fun j => Phi j s * sumN S_cnt (fun s' => Phi j s' * c s'))).
  { transitivity
      (sumN S_cnt
         (fun s' => sumN N (fun j => (Phi j s * Phi j s') * c s'))).
    { apply sumN_ext. intros s' Hs'.
      symmetry.
      apply sumN_scale_r. }
    rewrite (sumN_comm S_cnt N
      (fun s' j => (Phi j s * Phi j s') * c s')).
    apply sumN_ext. intros j Hj.
    transitivity
      (sumN S_cnt (fun s' => Phi j s * (Phi j s' * c s'))).
    { apply sumN_ext. intros s' Hs'. ring. }
    apply sumN_scale_l. }
  rewrite Hswap.
  reflexivity.
Qed.
