From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0135_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kmat : Mat) (J : Vec) (K11 K12 K22 K33 : R),
    Kmat 0%nat 0%nat = K11 ->
    Kmat 0%nat 1%nat = K12 ->
    Kmat 1%nat 0%nat = K12 ->
    Kmat 1%nat 1%nat = K22 ->
    Kmat 2%nat 2%nat = K33 ->
    Kmat 0%nat 2%nat = 0 ->
    Kmat 2%nat 0%nat = 0 ->
    Kmat 1%nat 2%nat = 0 ->
    Kmat 2%nat 1%nat = 0 ->
    (- (1 / 2) *
       sumN K_dim
         (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) *
       quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN 3%nat
       (fun i => sumN 3%nat (fun j => Kmat i j * (J i * J j))) =
     K11 * (J 0%nat * J 0%nat) +
     2 * K12 * (J 0%nat * J 1%nat) +
     K22 * (J 1%nat * J 1%nat) +
     K33 * (J 2%nat * J 2%nat)).
Proof.
  intros D K_dim L_mat q Kmat J K11 K12 K22 K33
         H00 H01 H10 H11 H22 H02 H20 H12 H21.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - cbn [sumN].
    rewrite H00, H01, H10, H11, H22, H02, H20, H12, H21.
    ring.
Qed.
