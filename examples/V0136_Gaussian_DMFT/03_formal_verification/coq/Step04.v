From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0136_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q J : Vec) (K : Mat),
    K 1%nat 0%nat = K 0%nat 1%nat ->
    K 2%nat 0%nat = K 0%nat 2%nat ->
    K 3%nat 0%nat = K 0%nat 3%nat ->
    K 2%nat 1%nat = K 1%nat 2%nat ->
    K 3%nat 1%nat = K 1%nat 3%nat ->
    K 3%nat 2%nat = K 2%nat 3%nat ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (- (1 / 2) * dot 4%nat J (fun i => sumN 4%nat (fun j => K i j * J j)) =
     - (1 / 2) *
       (K 0%nat 0%nat * J 0%nat * J 0%nat +
        K 1%nat 1%nat * J 1%nat * J 1%nat +
        K 2%nat 2%nat * J 2%nat * J 2%nat +
        K 3%nat 3%nat * J 3%nat * J 3%nat +
        2 * K 0%nat 1%nat * J 0%nat * J 1%nat +
        2 * K 0%nat 2%nat * J 0%nat * J 2%nat +
        2 * K 0%nat 3%nat * J 0%nat * J 3%nat +
        2 * K 1%nat 2%nat * J 1%nat * J 2%nat +
        2 * K 1%nat 3%nat * J 1%nat * J 3%nat +
        2 * K 2%nat 3%nat * J 2%nat * J 3%nat)).
Proof.
  intros D K_dim L_mat q J K H10 H20 H30 H21 H31 H32.
  repeat match goal with [ |- _ /\ _ ] => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hinner : dot 4%nat J (fun i => sumN 4%nat (fun j => K i j * J j)) =
      K 0%nat 0%nat * J 0%nat * J 0%nat +
      K 1%nat 1%nat * J 1%nat * J 1%nat +
      K 2%nat 2%nat * J 2%nat * J 2%nat +
      K 3%nat 3%nat * J 3%nat * J 3%nat +
      2 * K 0%nat 1%nat * J 0%nat * J 1%nat +
      2 * K 0%nat 2%nat * J 0%nat * J 2%nat +
      2 * K 0%nat 3%nat * J 0%nat * J 3%nat +
      2 * K 1%nat 2%nat * J 1%nat * J 2%nat +
      2 * K 1%nat 3%nat * J 1%nat * J 3%nat +
      2 * K 2%nat 3%nat * J 2%nat * J 3%nat).
    { unfold dot. simpl. rewrite H10, H20, H30, H21, H31, H32. ring. }
    rewrite Hinner. reflexivity.
Qed.
