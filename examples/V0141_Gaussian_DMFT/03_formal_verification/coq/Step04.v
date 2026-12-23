From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0141_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (K : Mat) (J : Vec),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    ((forall i j, K i j = K j i) ->
     - (1 / 2) *
       dot 3%nat J (fun i => sumN 3%nat (fun j => K i j * J j)) =
     - (1 / 2) *
       (K 0%nat 0%nat * J 0%nat ^ 2%nat + K 1%nat 1%nat * J 1%nat ^ 2%nat
        + K 2%nat 2%nat * J 2%nat ^ 2%nat
        + 2 * (K 0%nat 1%nat * J 0%nat * J 1%nat
               + K 0%nat 2%nat * J 0%nat * J 2%nat
               + K 1%nat 2%nat * J 1%nat * J 2%nat))).
Proof.
  intros D K_dim L_mat q K J.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - intros HK.
    assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat) by (symmetry; exact (HK 0%nat 1%nat)).
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat) by (symmetry; exact (HK 0%nat 2%nat)).
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat) by (symmetry; exact (HK 1%nat 2%nat)).
    assert (HA :
      dot 3%nat J (fun i => sumN 3%nat (fun j => K i j * J j)) =
      K 0%nat 0%nat * J 0%nat ^ 2%nat + K 1%nat 1%nat * J 1%nat ^ 2%nat
      + K 2%nat 2%nat * J 2%nat ^ 2%nat
      + 2 * (K 0%nat 1%nat * J 0%nat * J 1%nat
             + K 0%nat 2%nat * J 0%nat * J 2%nat
             + K 1%nat 2%nat * J 1%nat * J 2%nat)).
    { unfold dot.
      cbn [sumN].
      rewrite H10, H20, H21.
      ring. }
    rewrite HA.
    reflexivity.
Qed.
