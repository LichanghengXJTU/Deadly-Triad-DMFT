From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0077_step04_gaussian_bilinear_expansion :
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
     - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (forall (N : nat) (Kmat : Mat) (J : Vec),
     - (1 / 2) * sumN N (fun i => J i * sumN N (fun j => Kmat i j * J j))
     = - (1 / 2) * sumN N (fun j => sumN N (fun i => J i * (Kmat i j * J j)))).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros D K_dim L_mat q.
    apply eq08_gaussian_factor_quadratic_identity.
  - intros N Kmat J.
    assert (Hperm :
      sumN N (fun i => J i * sumN N (fun j => Kmat i j * J j))
      = sumN N (fun j => sumN N (fun i => J i * (Kmat i j * J j)))).
    { transitivity (sumN N (fun i => sumN N (fun j => J i * (Kmat i j * J j)))).
      - apply sumN_ext. intros i Hi.
        symmetry.
        exact (sumN_scale_l N (J i) (fun j => Kmat i j * J j)).
      - exact (sumN_comm N N (fun i j => J i * (Kmat i j * J j))). }
    rewrite Hperm.
    reflexivity.
Qed.
