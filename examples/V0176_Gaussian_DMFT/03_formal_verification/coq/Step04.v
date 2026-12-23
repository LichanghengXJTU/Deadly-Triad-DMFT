From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0176_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q J : Vec) (K : Mat),
    (forall a b : nat, (a < 3)%nat -> (b < 3)%nat -> K a b = K b a) ->
    (- (1 / 2) *
       sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2%nat)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (- (1 / 2) * dot 3%nat J (fun a : nat => sumN 3%nat (fun b : nat => K a b * J b))
       = - (1 / 2) *
           (K 0%nat 0%nat * (J 0%nat)^2%nat +
            K 1%nat 1%nat * (J 1%nat)^2%nat +
            K 2%nat 2%nat * (J 2%nat)^2%nat)
         - K 0%nat 1%nat * J 0%nat * J 1%nat
         - K 0%nat 2%nat * J 0%nat * J 2%nat
         - K 1%nat 2%nat * J 1%nat * J 2%nat).
Proof.
  intros D K_dim L_mat q J K HKsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat).
    { symmetry. apply HKsym; lia. }
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat).
    { symmetry. apply HKsym; lia. }
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat).
    { symmetry. apply HKsym; lia. }
    unfold dot.
    cbn [sumN].
    repeat rewrite H10; repeat rewrite H20; repeat rewrite H21.
    field; try lra.
Qed.
