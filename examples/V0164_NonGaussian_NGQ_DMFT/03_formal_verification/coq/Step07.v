From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0164_ngq_step07_kernel_span_projection :
  forall (N : nat) (inv_N inv_sN : R) (Phi : Mat) (c : Vec),
    inv_sN * inv_sN = inv_N ->
    (forall (i j : nat),
       gram_from_Phi N inv_N Phi i j =
       inv_N * sumN N (fun n => Phi i n * Phi j n)) ->
    forall i : nat,
      inv_sN * sumN N
        (fun n => Phi i n *
          (inv_sN * sumN N (fun j => Phi j n * c j)))
      =
      sumN N (fun j => gram_from_Phi N inv_N Phi i j * c j).
Proof.
  intros N inv_N inv_sN Phi c Hsq Hgram i.
  transitivity (inv_N * sumN N
    (fun n => Phi i n * sumN N (fun j => Phi j n * c j))).
  - transitivity (inv_sN * (inv_sN * sumN N
      (fun n => Phi i n * sumN N (fun j => Phi j n * c j)))).
    + apply Rmult_eq_compat_l.
      transitivity (sumN N
        (fun n => inv_sN * (Phi i n * sumN N (fun j => Phi j n * c j)))).
      * apply sumN_ext; intros n Hn; ring.
      * apply sumN_scale_l.
    + rewrite <- Hsq; ring.
  - transitivity (inv_N * sumN N
      (fun j => sumN N (fun n => Phi i n * Phi j n) * c j)).
    + apply Rmult_eq_compat_l.
      transitivity (sumN N
        (fun n => sumN N (fun j => Phi i n * (Phi j n * c j)))).
      * apply sumN_ext; intros n Hn.
        symmetry.
        apply sumN_scale_l.
      * rewrite (sumN_comm N N (fun n j => Phi i n * (Phi j n * c j))).
        apply sumN_ext; intros j Hj.
        transitivity (sumN N (fun n => (Phi i n * Phi j n) * c j)).
        -- apply sumN_ext; intros n Hn; ring.
        -- apply sumN_scale_r.
    + transitivity (sumN N
        (fun j => inv_N * (sumN N (fun n => Phi i n * Phi j n) * c j))).
      * symmetry; apply sumN_scale_l.
      * apply sumN_ext; intros j Hj.
        rewrite (Hgram i j).
        ring.
Qed.
