From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0255_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c d : Vec),
    let K := gram_from_Phi N (inv_sN * inv_sN) Phi in
    (forall s t, K s t = K t s) /\
    (sumN S_cnt (fun s => c s * sumN S_cnt (fun t => K s t * d t))
     =
     sumN S_cnt (fun t => d t * sumN S_cnt (fun s => K s t * c s))).
Proof.
  intros N S_cnt inv_sN Phi c d.
  cbv zeta.
  set (K := gram_from_Phi N (inv_sN * inv_sN) Phi).
  assert (Hsym : forall s t, K s t = K t s).
  { intros s t.
    unfold K, gram_from_Phi.
    try unfold dot.
    try cbn.
    first [ apply Rmult_eq_compat_l; apply sumN_ext; intros j Hj; ring
          | apply Rmult_eq_compat_r; apply sumN_ext; intros j Hj; ring
          | apply sumN_ext; intros j Hj; ring ]. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hsym.
  - transitivity (sumN S_cnt (fun s => sumN S_cnt (fun t => c s * (K s t * d t)))).
    + apply sumN_ext. intros s Hs.
      rewrite <- sumN_scale_l.
      reflexivity.
    + rewrite sumN_comm.
      apply sumN_ext. intros t Ht.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros s Hs.
      ring.
Qed.
