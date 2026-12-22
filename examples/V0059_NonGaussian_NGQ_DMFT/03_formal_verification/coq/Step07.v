From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w_from_c (N B : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) : Vec :=
  fun j => inv_sN * sumN B (fun k => Phi k j * cw k).

Definition step07_project (N B : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun i => inv_sN * sumN N (fun j => Phi i j * w j).

Lemma step07_projection_identity :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (i : nat),
    step07_project N B inv_sN Phi (step07_w_from_c N B inv_sN Phi cw) i =
    sumN B (fun k => gram_from_Phi N (inv_sN * inv_sN) Phi i k * cw k).
Proof.
  intros N B inv_sN Phi cw i.
  unfold step07_project, step07_w_from_c.

  assert (Hinner_scale :
    sumN N (fun j : nat => Phi i j * (inv_sN * sumN B (fun k : nat => Phi k j * cw k))) =
    inv_sN * sumN N (fun j : nat => Phi i j * sumN B (fun k : nat => Phi k j * cw k))).
  {
    transitivity (sumN N (fun j : nat => inv_sN * (Phi i j * sumN B (fun k : nat => Phi k j * cw k)))).
    - apply sumN_ext.
      intros j Hj.
      ring.
    - apply (sumN_scale_l N inv_sN (fun j : nat => Phi i j * sumN B (fun k : nat => Phi k j * cw k))).
  }

  assert (H1 :
    inv_sN * sumN N (fun j : nat => Phi i j *
      (inv_sN * sumN B (fun k : nat => Phi k j * cw k))) =
    (inv_sN * inv_sN) * sumN N (fun j : nat => Phi i j *
      sumN B (fun k : nat => Phi k j * cw k))).
  {
    rewrite Hinner_scale.
    ring.
  }
  rewrite H1.

  assert (Hsum_comm :
    sumN N (fun j : nat => Phi i j * sumN B (fun k : nat => Phi k j * cw k)) =
    sumN B (fun k : nat => sumN N (fun j : nat => Phi i j * (Phi k j * cw k)))).
  {
    transitivity (sumN N (fun j : nat => sumN B (fun k : nat => Phi i j * (Phi k j * cw k)))).
    - apply sumN_ext.
      intros j Hj.
      symmetry.
      apply (sumN_scale_l B (Phi i j) (fun k : nat => Phi k j * cw k)).
    - apply (sumN_comm N B (fun (j : nat) (k : nat) => Phi i j * (Phi k j * cw k))).
  }
  rewrite Hsum_comm.

  assert (Hfactor :
    sumN B (fun k : nat => sumN N (fun j : nat => Phi i j * (Phi k j * cw k))) =
    sumN B (fun k : nat => (sumN N (fun j : nat => Phi i j * Phi k j)) * cw k)).
  {
    apply sumN_ext.
    intros k Hk.
    transitivity (sumN N (fun j : nat => (Phi i j * Phi k j) * cw k)).
    - apply sumN_ext.
      intros j Hj.
      ring.
    - apply (sumN_scale_r N (cw k) (fun j : nat => Phi i j * Phi k j)).
  }
  rewrite Hfactor.

  assert (Hscale :
    (inv_sN * inv_sN) * sumN B (fun k : nat =>
      (sumN N (fun j : nat => Phi i j * Phi k j)) * cw k) =
    sumN B (fun k : nat =>
      ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi i j * Phi k j)) * cw k)).
  {
    transitivity (sumN B (fun k : nat => (inv_sN * inv_sN) *
      ((sumN N (fun j : nat => Phi i j * Phi k j)) * cw k))).
    - symmetry.
      apply (sumN_scale_l B (inv_sN * inv_sN) (fun k : nat => (sumN N (fun j : nat => Phi i j * Phi k j)) * cw k)).
    - apply sumN_ext.
      intros k Hk.
      ring.
  }
  rewrite Hscale.

  apply sumN_ext.
  intros k Hk.
  unfold gram_from_Phi.
  ring.
Qed.

Theorem v0059_ngq_step07_kernel_span_projection :
  forall (N M B : nat) (inv_sN inv_sM : R) (Phi Psi : Mat) (cw cp : Vec),
    (forall i : nat,
      step07_project N B inv_sN Phi (step07_w_from_c N B inv_sN Phi cw) i =
      sumN B (fun k => gram_from_Phi N (inv_sN * inv_sN) Phi i k * cw k))
    /\
    (forall i : nat,
      step07_project M B inv_sM Psi (step07_w_from_c M B inv_sM Psi cp) i =
      sumN B (fun k => gram_from_Phi M (inv_sM * inv_sM) Psi i k * cp k)).
Proof.
  intros N M B inv_sN inv_sM Phi Psi cw cp.
  split.
  - intros i.
    apply (step07_projection_identity N B inv_sN Phi cw i).
  - intros i.
    apply (step07_projection_identity M B inv_sM Psi cp i).
Qed.
