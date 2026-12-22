From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0067_step04_gaussian_bilinear_expansion :
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
      - (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (forall (Kmat : Mat) (J : Vec),
      - (1 / 2) * dot 3%nat J (fun i : nat => sumN 3%nat (fun j : nat => Kmat i j * J j))
      = - (1 / 2) *
        (J 0%nat * (Kmat 0%nat 0%nat * J 0%nat) +
         J 0%nat * (Kmat 0%nat 1%nat * J 1%nat) +
         J 0%nat * (Kmat 0%nat 2%nat * J 2%nat) +
         J 1%nat * (Kmat 1%nat 0%nat * J 0%nat) +
         J 1%nat * (Kmat 1%nat 1%nat * J 1%nat) +
         J 1%nat * (Kmat 1%nat 2%nat * J 2%nat) +
         J 2%nat * (Kmat 2%nat 0%nat * J 0%nat) +
         J 2%nat * (Kmat 2%nat 1%nat * J 1%nat) +
         J 2%nat * (Kmat 2%nat 2%nat * J 2%nat))).
Proof.
  split.
  - exact eq08_gaussian_factor_quadratic_identity.
  - intros Kmat J.
    assert (Hdot :
      dot 3%nat J (fun i : nat => sumN 3%nat (fun j : nat => Kmat i j * J j))
      = (J 0%nat * (Kmat 0%nat 0%nat * J 0%nat) +
         J 0%nat * (Kmat 0%nat 1%nat * J 1%nat) +
         J 0%nat * (Kmat 0%nat 2%nat * J 2%nat) +
         J 1%nat * (Kmat 1%nat 0%nat * J 0%nat) +
         J 1%nat * (Kmat 1%nat 1%nat * J 1%nat) +
         J 1%nat * (Kmat 1%nat 2%nat * J 2%nat) +
         J 2%nat * (Kmat 2%nat 0%nat * J 0%nat) +
         J 2%nat * (Kmat 2%nat 1%nat * J 1%nat) +
         J 2%nat * (Kmat 2%nat 2%nat * J 2%nat))).
    { unfold dot. cbn [sumN]. ring. }
    rewrite Hdot.
    reflexivity.
Qed.
