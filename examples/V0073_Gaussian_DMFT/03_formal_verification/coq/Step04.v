From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0073_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (J : Vec) (Kn : Mat),
    Kn 0%nat 1%nat = Kn 1%nat 0%nat ->
    Kn 0%nat 2%nat = Kn 2%nat 0%nat ->
    Kn 1%nat 2%nat = Kn 2%nat 1%nat ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    ( - (1 / 2) * dot 3%nat J (fun i => sumN 3%nat (fun j => Kn i j * J j))
      = - (1 / 2) * Kn 0%nat 0%nat * J 0%nat ^ 2
        - (1 / 2) * Kn 1%nat 1%nat * J 1%nat ^ 2
        - (1 / 2) * Kn 2%nat 2%nat * J 2%nat ^ 2
        - Kn 0%nat 1%nat * J 0%nat * J 1%nat
        - Kn 0%nat 2%nat * J 0%nat * J 2%nat
        - Kn 1%nat 2%nat * J 1%nat * J 2%nat ).
Proof.
  intros D K_dim L_mat q J Kn H01 H02 H12.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot; cbn [sumN].
    rewrite H01, H02, H12.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
