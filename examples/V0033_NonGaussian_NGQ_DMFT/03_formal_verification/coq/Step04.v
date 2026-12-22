From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0033_ngq_step04_trace_36_term_expansion :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat ->
       mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat ->
       mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu
      Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu
      Fmu ytau inv_sM w_R X Xhat.
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat Hpp Hss.
  exact (eq10_post_feature_average_36_term_expansion
           N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
           w_R X Xhat Hpp Hss).
Qed.
