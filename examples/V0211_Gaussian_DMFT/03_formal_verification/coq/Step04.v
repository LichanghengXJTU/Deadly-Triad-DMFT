From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0211_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q J : Vec) (Kstar : Mat),
    (forall i j : nat, Kstar i j = Kstar j i) ->
    ( - (1 / 2) * sumN K_dim
          (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * dot 4%nat J
          (fun i : nat => sumN 4%nat (fun j : nat => Kstar i j * J j))
      = - (1 / 2) *
          ( Kstar 0%nat 0%nat * J 0%nat * J 0%nat
          + Kstar 1%nat 1%nat * J 1%nat * J 1%nat
          + Kstar 2%nat 2%nat * J 2%nat * J 2%nat
          + Kstar 3%nat 3%nat * J 3%nat * J 3%nat
          + 2 * ( Kstar 0%nat 1%nat * J 0%nat * J 1%nat
                + Kstar 0%nat 2%nat * J 0%nat * J 2%nat
                + Kstar 0%nat 3%nat * J 0%nat * J 3%nat
                + Kstar 1%nat 2%nat * J 1%nat * J 2%nat
                + Kstar 1%nat 3%nat * J 1%nat * J 3%nat
                + Kstar 2%nat 3%nat * J 2%nat * J 3%nat ) ) ).
Proof.
  intros D K_dim L_mat q J Kstar Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (H10 : Kstar 1%nat 0%nat = Kstar 0%nat 1%nat) by exact (Hsym 1%nat 0%nat).
    assert (H20 : Kstar 2%nat 0%nat = Kstar 0%nat 2%nat) by exact (Hsym 2%nat 0%nat).
    assert (H30 : Kstar 3%nat 0%nat = Kstar 0%nat 3%nat) by exact (Hsym 3%nat 0%nat).
    assert (H21 : Kstar 2%nat 1%nat = Kstar 1%nat 2%nat) by exact (Hsym 2%nat 1%nat).
    assert (H31 : Kstar 3%nat 1%nat = Kstar 1%nat 3%nat) by exact (Hsym 3%nat 1%nat).
    assert (H32 : Kstar 3%nat 2%nat = Kstar 2%nat 3%nat) by exact (Hsym 3%nat 2%nat).
    assert (Hbil :
      dot 4%nat J (fun i : nat => sumN 4%nat (fun j : nat => Kstar i j * J j)) =
      ( Kstar 0%nat 0%nat * J 0%nat * J 0%nat
      + Kstar 1%nat 1%nat * J 1%nat * J 1%nat
      + Kstar 2%nat 2%nat * J 2%nat * J 2%nat
      + Kstar 3%nat 3%nat * J 3%nat * J 3%nat
      + 2 * ( Kstar 0%nat 1%nat * J 0%nat * J 1%nat
            + Kstar 0%nat 2%nat * J 0%nat * J 2%nat
            + Kstar 0%nat 3%nat * J 0%nat * J 3%nat
            + Kstar 1%nat 2%nat * J 1%nat * J 2%nat
            + Kstar 1%nat 3%nat * J 1%nat * J 3%nat
            + Kstar 2%nat 3%nat * J 2%nat * J 3%nat ) )).
    { unfold dot. cbn [sumN].
      rewrite H10, H20, H30, H21, H31, H32.
      ring. }
    rewrite Hbil. reflexivity.
Qed.
