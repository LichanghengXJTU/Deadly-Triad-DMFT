From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0056_step04_gaussian_bilinear_expansion :
  forall (P : Param4) (D K_dim : nat) (L_phi L_psi : Mat)
         (q_phi q_psi : Vec) (G : Mat),
    (forall i j, (i < K_dim)%nat -> (j < K_dim)%nat -> G j i = G i j) ->
    ( - (1 / 2) *
        sumN K_dim
          (fun k => (sumN D (fun i => L_phi i k * q_phi i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_phi) q_phi )
    /\
    ( - (1 / 2) *
        sumN K_dim
          (fun k => (sumN D (fun i => L_psi i k * q_psi i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_psi) q_psi )
    /\
    ( dot K_dim (p4_w P)
        (fun i => sumN K_dim (fun j => G i j * p4_w P j))
      = sumN K_dim
          (fun i => sumN K_dim
            (fun j => G j i * p4_w P j * p4_w P i)) ).
Proof.
  intros P D K_dim L_phi L_psi q_phi q_psi G Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    apply sumN_ext.
    intros i Hi.
    rewrite <- (sumN_scale_l K_dim (p4_w P i)
                  (fun j => G i j * p4_w P j)).
    apply sumN_ext.
    intros j Hj.
    rewrite <- (Hsym i j Hi Hj).
    ring.
Qed.
