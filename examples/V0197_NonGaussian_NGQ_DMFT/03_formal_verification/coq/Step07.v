From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0197_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (cw : nat -> R) (b : nat),
    inv_sN * sumN N (fun k => Phi b k *
      (inv_sN * sumN B (fun bp => Phi bp k * cw bp)))
    =
    sumN B (fun bp =>
      gram_from_Phi N (inv_sN * inv_sN) Phi b bp * cw bp).
Proof.
  intros N B inv_sN Phi cw b.
  unfold gram_from_Phi.
  rewrite <- (sumN_scale_l N inv_sN
    (fun k => Phi b k *
      (inv_sN * sumN B (fun bp => Phi bp k * cw bp)))).
  transitivity (sumN N (fun k =>
    sumN B (fun bp =>
      ((inv_sN * inv_sN) * (Phi b k * Phi bp k)) * cw bp))).
  - apply sumN_ext. intros k Hk.
    transitivity ((inv_sN * inv_sN) * Phi b k *
                  sumN B (fun bp => Phi bp k * cw bp)).
    + ring.
    + rewrite <- (sumN_scale_l B (inv_sN * inv_sN * Phi b k)
                    (fun bp => Phi bp k * cw bp)).
      apply sumN_ext. intros bp Hbp. ring.
  - rewrite (sumN_comm N B
      (fun k bp => ((inv_sN * inv_sN) * (Phi b k * Phi bp k)) * cw bp)).
    apply sumN_ext. intros bp Hbp.
    rewrite sumN_scale_r.
    apply (f_equal (fun x : R => x * cw bp)).
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun k => Phi b k * Phi bp k)).
    apply sumN_ext. intros k Hk. ring.
Qed.
