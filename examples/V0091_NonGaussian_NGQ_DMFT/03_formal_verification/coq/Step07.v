From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0091_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (r : nat),
    sumN S_cnt (fun s => gram_from_Phi N (inv_sN * inv_sN) Phi r s * c s)
    = (inv_sN * inv_sN) *
      sumN N (fun j => Phi r j *
        sumN S_cnt (fun s => Phi s j * c s)).
Proof.
  intros N S_cnt inv_sN Phi c r.
  unfold gram_from_Phi.
  assert (H1 :
    sumN S_cnt
      (fun s =>
         ((inv_sN * inv_sN) * sumN N (fun j => Phi r j * Phi s j)) * c s)
    = (inv_sN * inv_sN) *
      sumN S_cnt
        (fun s => sumN N (fun j => Phi r j * Phi s j * c s))).
  { rewrite <- sumN_scale_l.
    apply sumN_ext; intros s Hs.
    rewrite (sumN_scale_r N (c s) (fun j => Phi r j * Phi s j)).
    ring. }
  rewrite H1.
  assert (H2 :
    sumN S_cnt (fun s => sumN N (fun j => Phi r j * Phi s j * c s))
    = sumN N (fun j =>
        sumN S_cnt (fun s => Phi r j * Phi s j * c s))).
  { apply sumN_comm. }
  rewrite H2.
  assert (H3 :
    sumN N (fun j =>
      sumN S_cnt (fun s => Phi r j * Phi s j * c s))
    = sumN N (fun j =>
        Phi r j * sumN S_cnt (fun s => Phi s j * c s))).
  { apply sumN_ext; intros j Hj.
    assert (Hpt : forall s, (s < S_cnt)%nat ->
      Phi r j * Phi s j * c s = Phi r j * (Phi s j * c s)).
    { intros s Hs; ring. }
    rewrite (sumN_ext S_cnt
      (fun s => Phi r j * Phi s j * c s)
      (fun s => Phi r j * (Phi s j * c s)) Hpt).
    rewrite sumN_scale_l.
    reflexivity. }
  rewrite H3.
  reflexivity.
Qed.
