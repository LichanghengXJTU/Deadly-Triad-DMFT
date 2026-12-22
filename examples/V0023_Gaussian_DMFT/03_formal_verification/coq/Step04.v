From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0023_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
    (- (1 / 2) * sumN K_dim
        (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = sumN K_dim
         (fun k =>
            sumN D (fun i =>
              sumN D (fun j =>
                (L_mat i k * q i) * (L_mat j k * q j))))).
Proof.
  intros D K_dim L_mat q.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - apply sumN_ext; intros k Hk.
    transitivity
      (sumN D (fun i =>
         (L_mat i k * q i) *
         sumN D (fun j => L_mat j k * q j))).
    + symmetry.
      rewrite sumN_scale_r.
      ring.
    + apply sumN_ext; intros i Hi.
      symmetry.
      apply sumN_scale_l.
Qed.
