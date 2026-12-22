From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_kernel_from_features (x : Vec) (s s' : nat) : R :=
  1 + x s * x s' + (if Nat.eqb s s' then 1 else 0).

Theorem v0074_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    forall (Q Mvec : nat) (x : Vec) (st : nat -> nat) (Jmat : nat -> Vec),
      - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
        = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
      /\
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
        = S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
      /\
      sumN Q (fun p =>
        sumN Q (fun qidx =>
          step04_kernel_from_features x (st p) (st qidx) *
          dot Mvec (Jmat p) (Jmat qidx)))
        =
      sumN Q (fun p =>
        sumN Q (fun qidx => dot Mvec (Jmat p) (Jmat qidx)))
      + sumN Q (fun p =>
          sumN Q (fun qidx =>
            x (st p) * x (st qidx) * dot Mvec (Jmat p) (Jmat qidx)))
      + sumN Q (fun p =>
          sumN Q (fun qidx =>
            (if Nat.eqb (st p) (st qidx) then 1 else 0) *
            dot Mvec (Jmat p) (Jmat qidx))).
Proof.
  intros D K_dim L_mat q N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat Hpp Hss Q Mvec x st Jmat.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - exact (eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat Hpp Hss).
  - rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros p Hp.
    rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros qidx Hqidx.
    unfold step04_kernel_from_features.
    destruct (Nat.eqb (st p) (st qidx)) eqn:E; simpl; ring.
Qed.
