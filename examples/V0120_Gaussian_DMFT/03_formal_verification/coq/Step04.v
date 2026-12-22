From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0120_step04_gaussian_bilinear_expansion :
  forall (x J : Vec) (D K_dim : nat) (L_mat : Mat) (q : Vec),
    - (1 / 2) *
      ((dot 3%nat (fun _ : nat => 1) J) ^ 2
       + (dot 3%nat x J) ^ 2
       + dot 3%nat J J)
    =
    - (1 / 2) *
      ((2 + (x 0%nat) ^ 2) * ((J 0%nat) ^ 2)
       + (2 + (x 1%nat) ^ 2) * ((J 1%nat) ^ 2)
       + (2 + (x 2%nat) ^ 2) * ((J 2%nat) ^ 2)
       + 2 * (1 + (x 0%nat) * (x 1%nat)) * (J 0%nat) * (J 1%nat)
       + 2 * (1 + (x 0%nat) * (x 2%nat)) * (J 0%nat) * (J 2%nat)
       + 2 * (1 + (x 1%nat) * (x 2%nat)) * (J 1%nat) * (J 2%nat))
    /\
    - (1 / 2) *
      sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
    =
    - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q.
Proof.
  intros x J D K_dim L_mat q.
  repeat match goal with |- _ /\ _ => split end.
  - assert
      (Hcore :
         (dot 3%nat (fun _ : nat => 1) J) ^ 2
         + (dot 3%nat x J) ^ 2
         + dot 3%nat J J
         =
         (2 + (x 0%nat) ^ 2) * ((J 0%nat) ^ 2)
         + (2 + (x 1%nat) ^ 2) * ((J 1%nat) ^ 2)
         + (2 + (x 2%nat) ^ 2) * ((J 2%nat) ^ 2)
         + 2 * (1 + (x 0%nat) * (x 1%nat)) * (J 0%nat) * (J 1%nat)
         + 2 * (1 + (x 0%nat) * (x 2%nat)) * (J 0%nat) * (J 2%nat)
         + 2 * (1 + (x 1%nat) * (x 2%nat)) * (J 1%nat) * (J 2%nat))
      by (unfold dot, sumN; cbn; ring).
    rewrite Hcore.
    reflexivity.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
Qed.
