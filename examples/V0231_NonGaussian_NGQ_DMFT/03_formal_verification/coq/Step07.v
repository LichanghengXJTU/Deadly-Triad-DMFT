From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0231_ngq_step07_kernel_span_projection :
  forall (Sdim N : nat) (inv_sN inv_N : R) (Phi : Mat) (c : Vec),
    inv_sN * inv_sN = inv_N ->
    forall s : nat,
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      = sumN Sdim (fun t : nat => gram_from_Phi N inv_N Phi s t * c t).
Proof.
  intros Sdim N inv_sN inv_N Phi c Hinv s.
  assert (H1 :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
    = inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))).
  { rewrite <- (sumN_scale_l N inv_sN
        (fun j : nat => Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))).
    apply sumN_ext; intros j Hj; ring. }
  rewrite H1.
  replace (inv_sN * (inv_sN * sumN N (fun j : nat =>
              Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))))
    with (inv_N * sumN N (fun j : nat =>
              Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)))
    by (rewrite <- Hinv; ring).
  assert (Hswap :
    sumN N (fun j : nat =>
      Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))
    = sumN Sdim (fun t : nat =>
        sumN N (fun j : nat => Phi s j * (Phi t j * c t)))).
  { transitivity
      (sumN N (fun j : nat =>
        sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
    - apply sumN_ext; intros j Hj.
      symmetry.
      apply (sumN_scale_l Sdim (Phi s j)
               (fun t : nat => Phi t j * c t)).
    - apply sumN_comm. }
  rewrite Hswap.
  rewrite <- (sumN_scale_l Sdim inv_N
    (fun t : nat => sumN N (fun j : nat => Phi s j * (Phi t j * c t)))).
  apply sumN_ext; intros t Ht.
  unfold gram_from_Phi.
  replace (sumN N (fun j : nat => Phi s j * (Phi t j * c t)))
    with (sumN N (fun j : nat => (Phi s j * Phi t j) * c t))
    by (apply sumN_ext; intros j Hj; ring).
  rewrite sumN_scale_r.
  ring.
Qed.
