From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0187_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun i =>
      Phi s i * (inv_sN * sumN S_cnt (fun t => Phi t i * c t)))
    = sumN S_cnt (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S_cnt inv_sN Phi c s.
  assert (Hinner :
    sumN N (fun i => Phi s i * (inv_sN * sumN S_cnt (fun t => Phi t i * c t)))
    = inv_sN * sumN N (fun i => Phi s i * sumN S_cnt (fun t => Phi t i * c t))).
  { transitivity
      (sumN N (fun i => inv_sN * (Phi s i * sumN S_cnt (fun t => Phi t i * c t)))).
    - apply sumN_ext; intros i Hi; ring.
    - rewrite sumN_scale_l; reflexivity. }
  rewrite Hinner.
  replace (inv_sN * (inv_sN * sumN N (fun i =>
              Phi s i * sumN S_cnt (fun t => Phi t i * c t))))
    with ((inv_sN * inv_sN) * sumN N (fun i =>
              Phi s i * sumN S_cnt (fun t => Phi t i * c t)))
    by ring.
  assert (Hswapfun :
    sumN N (fun i => Phi s i * sumN S_cnt (fun t => Phi t i * c t))
    = sumN N (fun i => sumN S_cnt (fun t => Phi s i * (Phi t i * c t)))).
  { apply sumN_ext; intros i Hi.
    symmetry.
    rewrite sumN_scale_l.
    reflexivity. }
  rewrite Hswapfun.
  rewrite (sumN_comm N S_cnt (fun i t => Phi s i * (Phi t i * c t))).
  rewrite <- (sumN_scale_l S_cnt (inv_sN * inv_sN)
     (fun t => sumN N (fun i => Phi s i * (Phi t i * c t)))).
  apply sumN_ext; intros t Ht.
  assert (Hfactor :
    sumN N (fun i => Phi s i * (Phi t i * c t))
    = sumN N (fun i => (Phi s i * Phi t i) * c t)).
  { apply sumN_ext; intros i Hi; ring. }
  rewrite Hfactor.
  rewrite sumN_scale_r.
  unfold gram_from_Phi.
  ring.
Qed.
