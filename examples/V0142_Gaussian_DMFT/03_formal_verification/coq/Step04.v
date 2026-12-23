From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0142_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat G : Mat) (q J : Vec),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (dot D J (fun i => sumN D (fun j => G i j * J j))
     = sumN D (fun i => sumN D (fun j => G i j * J i * J j))).
Proof.
  intros D K_dim L_mat G q J.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l D (J i) (fun j => G i j * J j)).
    apply sumN_ext; intros j Hj.
    ring.
Qed.
