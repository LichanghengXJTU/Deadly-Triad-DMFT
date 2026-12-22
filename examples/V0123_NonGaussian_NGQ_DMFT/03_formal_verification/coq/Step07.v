From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0123_ngq_step07_kernel_span_projection :
  forall (N B n : nat) (inv_sN : R) (Phi : Mat)
         (u v : Vec) (Kphi : Mat) (F_n : nat -> R) (a_w : Mat),
    (sumN N (fun i =>
       sumN N (fun j =>
         gram_from_Phi N (inv_sN * inv_sN) Phi i j * u i * v j))
     =
     sumN N (fun j =>
       v j * sumN N (fun i =>
         gram_from_Phi N (inv_sN * inv_sN) Phi i j * u i)))
    /\
    (sumN N (fun i =>
       Kphi n i * sumN B (fun b => F_n b * a_w b i))
     =
     sumN B (fun b =>
       F_n b * sumN N (fun i => Kphi n i * a_w b i))).
Proof.
  intros N B n inv_sN Phi u v Kphi F_n a_w.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - rewrite sumN_comm.
    apply sumN_ext.
    intros j Hj.
    rewrite <- (sumN_scale_l N (v j)
      (fun i => gram_from_Phi N (inv_sN * inv_sN) Phi i j * u i)).
    apply sumN_ext.
    intros i Hi.
    ring.
  - assert (Hstep :
      sumN N (fun i =>
        Kphi n i * sumN B (fun b => F_n b * a_w b i))
      =
      sumN N (fun i =>
        sumN B (fun b => Kphi n i * (F_n b * a_w b i)))).
    { apply sumN_ext.
      intros i Hi.
      rewrite <- (sumN_scale_l B (Kphi n i)
        (fun b => F_n b * a_w b i)).
      apply sumN_ext.
      intros b Hb.
      ring. }
    rewrite Hstep.
    rewrite sumN_comm.
    apply sumN_ext.
    intros b Hb.
    rewrite <- (sumN_scale_l N (F_n b)
      (fun i => Kphi n i * a_w b i)).
    apply sumN_ext.
    intros i Hi.
    ring.
Qed.
