From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_quad4 (K : Mat) (J : Vec) : R :=
  - (1 / 2) * sumN 4%nat (fun i => sumN 4%nat (fun j => J i * K i j * J j)).

Theorem v0004_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (K : Mat) (J : Vec),
    (forall i j : nat, K i j = K j i) ->
    (- (1 / 2) *
         sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (step04_quad4 K J =
       - (1 / 2) *
         (K 0%nat 0%nat * J 0%nat ^ 2
          + K 1%nat 1%nat * J 1%nat ^ 2
          + K 2%nat 2%nat * J 2%nat ^ 2
          + K 3%nat 3%nat * J 3%nat ^ 2
          + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
          + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
          + 2 * K 0%nat 3%nat * J 0%nat * J 3%nat
          + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
          + 2 * K 1%nat 3%nat * J 1%nat * J 3%nat
          + 2 * K 2%nat 3%nat * J 2%nat * J 3%nat)).
Proof.
  intros D K_dim L_mat q K J Hsym.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_quad4.
    assert (Hsum :
      sumN 4%nat (fun i => sumN 4%nat (fun j => J i * K i j * J j))
      = K 0%nat 0%nat * J 0%nat ^ 2
        + K 1%nat 1%nat * J 1%nat ^ 2
        + K 2%nat 2%nat * J 2%nat ^ 2
        + K 3%nat 3%nat * J 3%nat ^ 2
        + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
        + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
        + 2 * K 0%nat 3%nat * J 0%nat * J 3%nat
        + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
        + 2 * K 1%nat 3%nat * J 1%nat * J 3%nat
        + 2 * K 2%nat 3%nat * J 2%nat * J 3%nat).
    { cbn [sumN].
      rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 2%nat 1%nat),
              (Hsym 3%nat 0%nat), (Hsym 3%nat 1%nat), (Hsym 3%nat 2%nat).
      ring. }
    rewrite Hsum.
    reflexivity.
Qed.
