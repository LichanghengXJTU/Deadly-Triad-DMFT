From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_bilinear (n : nat) (K : Mat) (J : Vec) : R :=
  - (1 / 2) * sumN n (fun i => sumN n (fun j => K i j * J i * J j)).

Definition step04_bilinear_expanded3 (K : Mat) (J : Vec) : R :=
  - (1 / 2) *
    (K 0%nat 0%nat * J 0%nat * J 0%nat + K 1%nat 1%nat * J 1%nat * J 1%nat + K 2%nat 2%nat * J 2%nat * J 2%nat
     + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
     + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
     + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat).

Theorem v0220_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (J : Vec) (K : Mat),
    K 0%nat 1%nat = K 1%nat 0%nat ->
    K 0%nat 2%nat = K 2%nat 0%nat ->
    K 1%nat 2%nat = K 2%nat 1%nat ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (step04_bilinear 3%nat K J = step04_bilinear_expanded3 K J).
Proof.
  intros D K_dim L_mat q J K H01 H02 H12.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_bilinear, step04_bilinear_expanded3.
    assert (Hsum :
      sumN 3%nat (fun i => sumN 3%nat (fun j => K i j * J i * J j)) =
      K 0%nat 0%nat * J 0%nat * J 0%nat + K 1%nat 1%nat * J 1%nat * J 1%nat + K 2%nat 2%nat * J 2%nat * J 2%nat
      + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
      + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
      + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat).
    { cbn [sumN]. rewrite H01, H02, H12. ring. }
    rewrite Hsum. reflexivity.
Qed.
