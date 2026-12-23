From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0151_step04_gaussian_bilinear_expansion :
  (forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R),
     - (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (forall (N M : nat) (KB : KernelBlocks)
          (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
          (w_R : Vec) (X Xhat : Param3),
     (forall i j : nat, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
     (forall i j : nat, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
     S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact eq08_gaussian_factor_quadratic_identity.
  - intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat HsN HsM.
    apply eq10_post_feature_average_36_term_expansion.
    + exact HsN.
    + exact HsM.
Qed.
