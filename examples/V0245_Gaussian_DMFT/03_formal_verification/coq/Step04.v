From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0245_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L : Mat) (q : Vec) (K : Mat) (J : Vec),
    (- (1 / 2) * sumN K_dim
        (fun k => (sumN D (fun i => L i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L) q)
    /\
    ((forall i j, K i j = K j i) ->
     - (1 / 2) * sumN 3%nat
         (fun i => sumN 3%nat (fun j => J i * J j * K i j)) =
     - (1 / 2) *
         (K 0%nat 0%nat * J 0%nat * J 0%nat + K 1%nat 1%nat * J 1%nat * J 1%nat + K 2%nat 2%nat * J 2%nat * J 2%nat
          + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
          + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat)).
Proof.
  intros D K_dim L q K J.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - intros HK.
    set (h := 1 / 2).
    cbn [sumN].
    assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat) by (apply HK).
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat) by (apply HK).
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat) by (apply HK).
    rewrite H10, H20, H21.
    ring.
Qed.
