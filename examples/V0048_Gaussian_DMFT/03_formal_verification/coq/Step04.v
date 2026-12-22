From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0048_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (J : Vec) (Kmat : Mat),
    Kmat 1%nat 0%nat = Kmat 0%nat 1%nat ->
    Kmat 2%nat 0%nat = Kmat 0%nat 2%nat ->
    Kmat 2%nat 1%nat = Kmat 1%nat 2%nat ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * dot 3%nat J (fun i => sumN 3%nat (fun j => Kmat i j * J j))
      = - (1 / 2) *
          (J 0%nat * J 0%nat * Kmat 0%nat 0%nat +
           J 1%nat * J 1%nat * Kmat 1%nat 1%nat +
           J 2%nat * J 2%nat * Kmat 2%nat 2%nat +
           2 * J 0%nat * J 1%nat * Kmat 0%nat 1%nat +
           2 * J 0%nat * J 2%nat * Kmat 0%nat 2%nat +
           2 * J 1%nat * J 2%nat * Kmat 1%nat 2%nat) ).
Proof.
  intros D K_dim L_mat q J Kmat H10 H20 H21.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hcore :
        dot 3%nat J (fun i => sumN 3%nat (fun j => Kmat i j * J j)) =
        (J 0%nat * J 0%nat * Kmat 0%nat 0%nat +
         J 1%nat * J 1%nat * Kmat 1%nat 1%nat +
         J 2%nat * J 2%nat * Kmat 2%nat 2%nat +
         2 * J 0%nat * J 1%nat * Kmat 0%nat 1%nat +
         2 * J 0%nat * J 2%nat * Kmat 0%nat 2%nat +
         2 * J 1%nat * J 2%nat * Kmat 1%nat 2%nat)).
    { unfold dot. simpl. rewrite H10, H20, H21. ring. }
    rewrite Hcore. reflexivity.
Qed.
