From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0035_ngq_step07_kernel_span_projection :
  forall (N M : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (i : nat),
    inv_sN *
      sumN N (fun k =>
        Phi i k * (inv_sN * sumN M (fun j => Phi j k * cw j)))
    =
    sumN M (fun j =>
      gram_from_Phi N (inv_sN * inv_sN) Phi i j * cw j).
Proof.
  intros N M inv_sN Phi cw i.
  unfold gram_from_Phi.
  assert (Hinner : forall k,
    Phi i k * (inv_sN * sumN M (fun j => Phi j k * cw j))
    = inv_sN * sumN M (fun j => (Phi i k * Phi j k) * cw j)).
  { intro k.
    replace (Phi i k * (inv_sN * sumN M (fun j => Phi j k * cw j)))
      with (inv_sN * (Phi i k * sumN M (fun j => Phi j k * cw j))) by ring.
    rewrite <- (sumN_scale_l M (Phi i k) (fun j => Phi j k * cw j)).
    apply (f_equal (fun X => inv_sN * X)).
    apply sumN_ext; intros j Hj; ring.
  }
  rewrite (sumN_ext N
    (fun k => Phi i k * (inv_sN * sumN M (fun j => Phi j k * cw j)))
    (fun k => inv_sN * sumN M (fun j => (Phi i k * Phi j k) * cw j))
    (fun k Hk => Hinner k)).
  rewrite (sumN_scale_l N inv_sN
    (fun k => sumN M (fun j => (Phi i k * Phi j k) * cw j))).
  replace (inv_sN * (inv_sN * sumN N (fun k => sumN M (fun j => (Phi i k * Phi j k) * cw j))))
    with ((inv_sN * inv_sN) * sumN N (fun k => sumN M (fun j => (Phi i k * Phi j k) * cw j))) by ring.
  rewrite (sumN_comm N M (fun k j => (Phi i k * Phi j k) * cw j)).
  rewrite (sumN_ext M
    (fun j => sumN N (fun k => (Phi i k * Phi j k) * cw j))
    (fun j => (sumN N (fun k => Phi i k * Phi j k)) * cw j)
    (fun j Hj => sumN_scale_r N (cw j) (fun k => Phi i k * Phi j k))).
  symmetry.
  rewrite <- (sumN_scale_l M (inv_sN * inv_sN)
    (fun j => (sumN N (fun k => Phi i k * Phi j k)) * cw j)).
  apply sumN_ext; intros j Hj.
  exact (Rmult_assoc (inv_sN * inv_sN)
    (sumN N (fun k => Phi i k * Phi j k)) (cw j)).
Qed.
