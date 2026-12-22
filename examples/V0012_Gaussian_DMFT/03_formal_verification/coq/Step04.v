From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0012_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (B : nat) (Kmat : Mat) (u v : nat -> Vec),
    - (1 / 2) * sumN K_dim
        (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    sumN B (fun b =>
        sumN B (fun b' => Kmat b b' * dot D (u b) (v b')))
      =
    sumN D (fun d =>
        sumN B (fun b =>
            sumN B (fun b' => Kmat b b' * (u b d * v b' d)))).
Proof.
  intros D K_dim L_mat q B Kmat u v.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold dot.
    rewrite <- (sumN_comm B D
      (fun b d => sumN B (fun b' => Kmat b b' * (u b d * v b' d)))).
    apply sumN_ext; intros b Hb.
    rewrite (sumN_comm D B
      (fun d b' => Kmat b b' * (u b d * v b' d))).
    apply sumN_ext; intros b' Hb'.
    rewrite <- (sumN_scale_l D (Kmat b b')
      (fun d => u b d * v b' d)).
    reflexivity.
Qed.
