From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0131_ngq_step07_kernel_span_projection :
  forall (N Bn : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (b : nat),
    inv_sN * sumN N (fun k => Phi b k * (inv_sN * sumN Bn (fun j => Phi j k * c j)))
    = sumN Bn (fun j => gram_from_Phi N (inv_sN * inv_sN) Phi b j * c j).
Proof.
  intros N Bn inv_sN Phi c b.
  unfold gram_from_Phi.
  assert (Hstep1 :
    sumN N (fun k => Phi b k * (inv_sN * sumN Bn (fun j => Phi j k * c j)))
    = sumN N (fun k => inv_sN * (Phi b k * sumN Bn (fun j => Phi j k * c j)))).
  { apply sumN_ext; intros k Hk; ring. }
  rewrite Hstep1.
  rewrite sumN_scale_l.
  assert (Hmaps :
    sumN N (fun k => Phi b k * sumN Bn (fun j => Phi j k * c j))
    = sumN N (fun k => sumN Bn (fun j => Phi b k * (Phi j k * c j)))).
  { apply sumN_ext; intros k Hk.
    symmetry.
    apply sumN_scale_l. }
  rewrite Hmaps.
  rewrite sumN_comm.
  replace (inv_sN * (inv_sN * sumN Bn (fun j => sumN N (fun k => Phi b k * (Phi j k * c j)))))
    with ((inv_sN * inv_sN) * sumN Bn (fun j => sumN N (fun k => Phi b k * (Phi j k * c j))))
    by ring.
  assert (Hrhs :
    sumN Bn (fun j => ((inv_sN * inv_sN) * sumN N (fun k => Phi b k * Phi j k)) * c j)
    = (inv_sN * inv_sN) * sumN Bn (fun j => sumN N (fun k => Phi b k * (Phi j k * c j)))).
  { rewrite <- (sumN_scale_l Bn (inv_sN * inv_sN)
      (fun j => sumN N (fun k => Phi b k * (Phi j k * c j)))).
    apply sumN_ext; intros j Hj.
    transitivity ((inv_sN * inv_sN) *
      ((sumN N (fun k => Phi b k * Phi j k)) * c j)).
    - ring.
    - rewrite <- sumN_scale_r.
      f_equal.
      apply sumN_ext; intros k Hk; ring. }
  symmetry.
  exact Hrhs.
Qed.
