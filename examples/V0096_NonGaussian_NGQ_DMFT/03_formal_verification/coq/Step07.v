From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0096_ngq_step07_kernel_span_projection :
  forall (M N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N
      (fun k => Phi s k * (inv_sN * sumN M (fun x => Phi x k * c x)))
    =
    sumN M
      (fun x => gram_from_Phi N (inv_sN * inv_sN) Phi s x * c x).
Proof.
  intros M N inv_sN Phi c s.
  unfold gram_from_Phi.
  set (Ttarget := (inv_sN * inv_sN) * sumN N
    (fun k => sumN M (fun x => (Phi s k * Phi x k) * c x))).
  assert (HL : inv_sN * sumN N
    (fun k => Phi s k * (inv_sN * sumN M (fun x => Phi x k * c x))) = Ttarget).
  {
    rewrite <- (sumN_scale_l N inv_sN
      (fun k => Phi s k * (inv_sN * sumN M (fun x => Phi x k * c x)))).
    transitivity (sumN N (fun k => (inv_sN * inv_sN) *
      (Phi s k * sumN M (fun x => Phi x k * c x)))).
    - apply sumN_ext; intros k Hk; ring.
    - rewrite (sumN_scale_l N (inv_sN * inv_sN)
        (fun k => Phi s k * sumN M (fun x => Phi x k * c x))).
      apply Rmult_eq_compat_l.
      apply sumN_ext; intros k Hk.
      rewrite <- (sumN_scale_l M (Phi s k) (fun x => Phi x k * c x)).
      apply sumN_ext; intros x Hx; ring.
  }
  assert (HR : sumN M
    (fun x => ((inv_sN * inv_sN) * sumN N (fun k => Phi s k * Phi x k)) * c x) = Ttarget).
  {
    transitivity (sumN M (fun x => (inv_sN * inv_sN) *
      (sumN N (fun k => Phi s k * Phi x k) * c x))).
    - apply sumN_ext; intros x Hx; ring.
    - transitivity ((inv_sN * inv_sN) * sumN M
        (fun x => sumN N (fun k => (Phi s k * Phi x k) * c x))).
      + rewrite (sumN_scale_l M (inv_sN * inv_sN)
          (fun x => sumN N (fun k => Phi s k * Phi x k) * c x)).
        apply Rmult_eq_compat_l.
        apply sumN_ext; intros x Hx.
        rewrite (sumN_scale_r N (c x) (fun k => Phi s k * Phi x k)).
        reflexivity.
      + apply Rmult_eq_compat_l.
        rewrite <- (sumN_comm N M (fun k x => (Phi s k * Phi x k) * c x)).
        reflexivity.
  }
  transitivity Ttarget.
  - exact HL.
  - symmetry; exact HR.
Qed.
