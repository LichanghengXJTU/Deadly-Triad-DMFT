From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0100_ngq_step07_kernel_span_projection :
  forall (N B : nat) (invN : R) (Phi : Mat) (c : nat -> R) (b : nat),
    sumN B (fun d => gram_from_Phi N invN Phi b d * c d)
    = invN * sumN N (fun k => Phi b k * sumN B (fun d => Phi d k * c d)).
Proof.
  intros N B invN Phi c b.
  unfold gram_from_Phi.
  assert (H1 :
    sumN B (fun d => invN * sumN N (fun k => Phi b k * Phi d k) * c d)
    = sumN B (fun d => invN * (sumN N (fun k => Phi b k * Phi d k) * c d))).
  { apply sumN_ext; intros d Hd; ring. }
  rewrite H1.
  rewrite (sumN_scale_l B invN (fun d => sumN N (fun k => Phi b k * Phi d k) * c d)).
  apply Rmult_eq_compat_l.
  assert (H2 :
    sumN B (fun d => sumN N (fun k => Phi b k * Phi d k) * c d)
    = sumN B (fun d => sumN N (fun k => (Phi b k * Phi d k) * c d))).
  { apply sumN_ext; intros d Hd.
    rewrite <- (sumN_scale_r N (c d) (fun k => Phi b k * Phi d k)).
    reflexivity. }
  rewrite H2.
  rewrite (sumN_comm B N (fun d k => (Phi b k * Phi d k) * c d)).
  apply sumN_ext; intros k Hk.
  assert (H3 :
    sumN B (fun d => (Phi b k * Phi d k) * c d)
    = sumN B (fun d => Phi b k * (Phi d k * c d))).
  { apply sumN_ext; intros d Hd; ring. }
  rewrite H3.
  rewrite (sumN_scale_l B (Phi b k) (fun d => Phi d k * c d)).
  reflexivity.
Qed.
