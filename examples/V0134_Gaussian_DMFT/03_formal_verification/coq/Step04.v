From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0134_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (K : Mat) (xj : Vec),
    K 0%nat 1%nat = K 1%nat 0%nat ->
    K 0%nat 2%nat = K 2%nat 0%nat ->
    K 1%nat 2%nat = K 2%nat 1%nat ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * dot 3%nat xj (fun i => sumN 3%nat (fun j => K i j * xj j))
      = - (1 / 2) * K 0%nat 0%nat * (xj 0%nat) ^ 2
        - K 0%nat 1%nat * (xj 0%nat) * (xj 1%nat)
        - K 0%nat 2%nat * (xj 0%nat) * (xj 2%nat)
        - (1 / 2) * K 1%nat 1%nat * (xj 1%nat) ^ 2
        - K 1%nat 2%nat * (xj 1%nat) * (xj 2%nat)
        - (1 / 2) * K 2%nat 2%nat * (xj 2%nat) ^ 2 ).
Proof.
  intros D K_dim L_mat q K xj H01 H02 H12.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold dot.
    cbn [sumN].
    rewrite <- H01, <- H02, <- H12.
    field; try lra; try nra.
Qed.
