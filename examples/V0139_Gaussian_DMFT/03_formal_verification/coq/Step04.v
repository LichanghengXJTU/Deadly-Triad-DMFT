From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0139_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (J : Vec) (G : Mat),
    (- (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * dot 3%nat J (fun i : nat => sumN 3%nat (fun j : nat => G i j * J j))
       = - (1 / 2) *
         (G 0%nat 0%nat * J 0%nat * J 0%nat
          + G 0%nat 1%nat * J 0%nat * J 1%nat
          + G 0%nat 2%nat * J 0%nat * J 2%nat
          + G 1%nat 0%nat * J 1%nat * J 0%nat
          + G 1%nat 1%nat * J 1%nat * J 1%nat
          + G 1%nat 2%nat * J 1%nat * J 2%nat
          + G 2%nat 0%nat * J 2%nat * J 0%nat
          + G 2%nat 1%nat * J 2%nat * J 1%nat
          + G 2%nat 2%nat * J 2%nat * J 2%nat)).
Proof.
  intros D K_dim L_mat q J G.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hdot :
      dot 3%nat J (fun i : nat => sumN 3%nat (fun j : nat => G i j * J j))
      = G 0%nat 0%nat * J 0%nat * J 0%nat
        + G 0%nat 1%nat * J 0%nat * J 1%nat
        + G 0%nat 2%nat * J 0%nat * J 2%nat
        + G 1%nat 0%nat * J 1%nat * J 0%nat
        + G 1%nat 1%nat * J 1%nat * J 1%nat
        + G 1%nat 2%nat * J 1%nat * J 2%nat
        + G 2%nat 0%nat * J 2%nat * J 0%nat
        + G 2%nat 1%nat * J 2%nat * J 1%nat
        + G 2%nat 2%nat * J 2%nat * J 2%nat) by (unfold dot; simpl; ring).
    rewrite Hdot.
    reflexivity.
Qed.
