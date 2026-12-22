From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0041_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (K4 : nat -> nat -> R) (J : Vec),
    (forall i j, K4 i j = K4 j i) ->
    (
      - (1 / 2) *
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      =
      - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    )
    /\
    (
      - (1 / 2) *
        sumN 4%nat (fun i => sumN 4%nat (fun j => J i * K4 i j * J j))
      =
      - (1 / 2) *
        (
          K4 0%nat 0%nat * (J 0%nat) ^ 2 +
          2 * K4 0%nat 1%nat * J 0%nat * J 1%nat +
          2 * K4 0%nat 2%nat * J 0%nat * J 2%nat +
          2 * K4 0%nat 3%nat * J 0%nat * J 3%nat +
          K4 1%nat 1%nat * (J 1%nat) ^ 2 +
          2 * K4 1%nat 2%nat * J 1%nat * J 2%nat +
          2 * K4 1%nat 3%nat * J 1%nat * J 3%nat +
          K4 2%nat 2%nat * (J 2%nat) ^ 2 +
          2 * K4 2%nat 3%nat * J 2%nat * J 3%nat +
          K4 3%nat 3%nat * (J 3%nat) ^ 2
        )
    ).
Proof.
  intros D K_dim L_mat q K4 J Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hbil :
      sumN 4%nat (fun i => sumN 4%nat (fun j => J i * K4 i j * J j)) =
      (
        K4 0%nat 0%nat * (J 0%nat) ^ 2 +
        2 * K4 0%nat 1%nat * J 0%nat * J 1%nat +
        2 * K4 0%nat 2%nat * J 0%nat * J 2%nat +
        2 * K4 0%nat 3%nat * J 0%nat * J 3%nat +
        K4 1%nat 1%nat * (J 1%nat) ^ 2 +
        2 * K4 1%nat 2%nat * J 1%nat * J 2%nat +
        2 * K4 1%nat 3%nat * J 1%nat * J 3%nat +
        K4 2%nat 2%nat * (J 2%nat) ^ 2 +
        2 * K4 2%nat 3%nat * J 2%nat * J 3%nat +
        K4 3%nat 3%nat * (J 3%nat) ^ 2
      )) by (
        simpl;
        rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 2%nat 1%nat),
                (Hsym 3%nat 0%nat), (Hsym 3%nat 1%nat), (Hsym 3%nat 2%nat);
        ring).
    rewrite Hbil.
    reflexivity.
Qed.
