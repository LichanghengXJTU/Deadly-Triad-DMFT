From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0205_step04_gaussian_bilinear_expansion :
  forall (N D : nat) (L_mat : Mat) (Q : Vec)
         (K : nat -> nat -> R) (J : nat -> R),
    (forall a b, K a b = K b a) ->
    ((- (1 / 2) * sumN N (fun k => (sumN D (fun i => L_mat i k * Q i)) ^ 2)
        = - (1 / 2) * quad_form D (mat_mul_gram D N L_mat) Q)
     /\
     (- (1 / 2) * sumN 3%nat (fun a => J a * sumN 3%nat (fun b => K a b * J b))
        = - (1 / 2) *
          (K 0%nat 0%nat * J 0%nat ^ 2
           + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
           + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
           + K 1%nat 1%nat * J 1%nat ^ 2
           + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
           + K 2%nat 2%nat * J 2%nat ^ 2))).
Proof.
  intros N D L_mat Q K J Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat).
    { exact (Hsym 1%nat 0%nat). }
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat).
    { exact (Hsym 2%nat 0%nat). }
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat).
    { exact (Hsym 2%nat 1%nat). }
    assert (Hsum :
      sumN 3%nat (fun a => J a * sumN 3%nat (fun b => K a b * J b)) =
      (K 0%nat 0%nat * J 0%nat ^ 2
       + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
       + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
       + K 1%nat 1%nat * J 1%nat ^ 2
       + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
       + K 2%nat 2%nat * J 2%nat ^ 2)).
    { cbn [sumN]. rewrite H10, H20, H21. ring. }
    rewrite Hsum. reflexivity.
Qed.
