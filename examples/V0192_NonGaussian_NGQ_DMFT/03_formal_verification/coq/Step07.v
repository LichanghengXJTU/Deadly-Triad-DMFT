From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_span_identity :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (u c : Vec),
    (forall j, (j < N)%nat ->
       u j = inv_sN * sumN B (fun bp => Phi bp j * c bp)) ->
    forall b, (b < B)%nat ->
      inv_sN * sumN N (fun j => Phi b j * u j) =
      sumN B (fun bp => gram_from_Phi N (inv_sN * inv_sN) Phi b bp * c bp).
Proof.
  intros N B inv_sN Phi u c Hu b Hb.
  assert (Hu_sum :
    sumN N (fun j => Phi b j * u j) =
    sumN N (fun j => Phi b j *
      (inv_sN * sumN B (fun bp => Phi bp j * c bp)))).
  { apply sumN_ext. intros j Hj. rewrite (Hu j Hj). reflexivity. }
  rewrite Hu_sum.
  assert (Hstep1 :
    sumN N (fun j => Phi b j *
      (inv_sN * sumN B (fun bp => Phi bp j * c bp))) =
    inv_sN * sumN N (fun j => Phi b j *
      sumN B (fun bp => Phi bp j * c bp))).
  { transitivity
      (sumN N (fun j => inv_sN *
        (Phi b j * sumN B (fun bp => Phi bp j * c bp)))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite Hstep1.
  assert (Hstep2 :
    sumN N (fun j => Phi b j *
      sumN B (fun bp => Phi bp j * c bp)) =
    sumN N (fun j => sumN B (fun bp =>
      Phi b j * (Phi bp j * c bp)))).
  { apply sumN_ext. intros j Hj. symmetry.
    apply sumN_scale_l. }
  rewrite Hstep2.
  rewrite (sumN_comm N B
    (fun j bp => Phi b j * (Phi bp j * c bp))).
  assert (Hdist :
    inv_sN * (inv_sN *
      sumN B (fun bp => sumN N (fun j =>
        Phi b j * (Phi bp j * c bp)))) =
    sumN B (fun bp => (inv_sN * inv_sN) *
      sumN N (fun j => Phi b j * (Phi bp j * c bp)))).
  { transitivity ((inv_sN * inv_sN) *
      sumN B (fun bp => sumN N (fun j =>
        Phi b j * (Phi bp j * c bp)))).
    - ring.
    - symmetry. apply sumN_scale_l. }
  rewrite Hdist.
  apply sumN_ext. intros bp Hbp.
  rewrite (sumN_ext N
    (fun j => Phi b j * (Phi bp j * c bp))
    (fun j => (Phi b j * Phi bp j) * c bp)).
  2: { intros j Hj. ring. }
  rewrite sumN_scale_r.
  unfold gram_from_Phi.
  ring.
Qed.

Theorem v0192_ngq_step07_kernel_span_projection :
  forall (N M B : nat) (inv_sN inv_sM : R) (Phi Psi : Mat)
         (w theta_pi theta_mu cw cpi cmu : Vec),
    (forall j, (j < N)%nat ->
       w j = inv_sN * sumN B (fun bp => Phi bp j * cw bp)) ->
    (forall j, (j < M)%nat ->
       theta_pi j = inv_sM * sumN B (fun bp => Psi bp j * cpi bp)) ->
    (forall j, (j < M)%nat ->
       theta_mu j = inv_sM * sumN B (fun bp => Psi bp j * cmu bp)) ->
    forall b, (b < B)%nat ->
      (inv_sN * sumN N (fun j => Phi b j * w j) =
       sumN B (fun bp =>
         gram_from_Phi N (inv_sN * inv_sN) Phi b bp * cw bp)) /\
      (inv_sM * sumN M (fun j => Psi b j * theta_pi j) =
       sumN B (fun bp =>
         gram_from_Phi M (inv_sM * inv_sM) Psi b bp * cpi bp)) /\
      (inv_sM * sumN M (fun j => Psi b j * theta_mu j) =
       sumN B (fun bp =>
         gram_from_Phi M (inv_sM * inv_sM) Psi b bp * cmu bp)).
Proof.
  intros N M B inv_sN inv_sM Phi Psi
         w theta_pi theta_mu cw cpi cmu Hw Hpi Hmu b Hb.
  repeat match goal with |- _ /\ _ => split end.
  - exact (Step07_kernel_span_identity N B inv_sN Phi w cw Hw b Hb).
  - exact (Step07_kernel_span_identity M B inv_sM Psi theta_pi cpi Hpi b Hb).
  - exact (Step07_kernel_span_identity M B inv_sM Psi theta_mu cmu Hmu b Hb).
Qed.
