From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0050_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (b : nat),
    sumN B (fun b' => gram_from_Phi N (inv_sN * inv_sN) Phi b b' * c b')
    = sumN N (fun j =>
        (inv_sN * inv_sN) *
        (Phi b j * sumN B (fun b' => Phi b' j * c b'))).
Proof.
  intros N B inv_sN Phi c b.
  unfold gram_from_Phi.
  transitivity (sumN N (fun j =>
    sumN B (fun b' =>
      (inv_sN * inv_sN) * (Phi b j * (Phi b' j * c b'))))).
  - transitivity (sumN B (fun b' =>
        sumN N (fun j =>
          ((inv_sN * inv_sN) * (Phi b j * Phi b' j)) * c b'))).
    + apply sumN_ext; intros b' Hb'.
      rewrite sumN_scale_r.
      rewrite sumN_scale_l.
      reflexivity.
    + rewrite sumN_comm.
      apply sumN_ext; intros j Hj.
      apply sumN_ext; intros b' Hb'.
      ring.
  - apply sumN_ext; intros j Hj.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
