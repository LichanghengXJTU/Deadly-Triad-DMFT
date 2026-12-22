From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0080_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kmat : Mat) (Jv : Vec),
    (forall i j, (i < 4)%nat -> (j < 4)%nat -> Kmat i j = Kmat j i) ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * sumN 4%nat (fun i => Jv i * sumN 4%nat (fun j => Kmat i j * Jv j))
       = - (1 / 2) *
           (Kmat 0%nat 0%nat * Jv 0%nat * Jv 0%nat
            + Kmat 1%nat 1%nat * Jv 1%nat * Jv 1%nat
            + Kmat 2%nat 2%nat * Jv 2%nat * Jv 2%nat
            + Kmat 3%nat 3%nat * Jv 3%nat * Jv 3%nat
            + 2 * (Kmat 0%nat 1%nat * Jv 0%nat * Jv 1%nat
                   + Kmat 0%nat 2%nat * Jv 0%nat * Jv 2%nat
                   + Kmat 0%nat 3%nat * Jv 0%nat * Jv 3%nat
                   + Kmat 1%nat 2%nat * Jv 1%nat * Jv 2%nat
                   + Kmat 1%nat 3%nat * Jv 1%nat * Jv 3%nat
                   + Kmat 2%nat 3%nat * Jv 2%nat * Jv 3%nat))).
Proof.
  intros D K_dim L_mat q Kmat Jv Hsym.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (H10 : Kmat 1%nat 0%nat = Kmat 0%nat 1%nat).
    { apply Hsym; repeat constructor. }
    assert (H20 : Kmat 2%nat 0%nat = Kmat 0%nat 2%nat).
    { apply Hsym; repeat constructor. }
    assert (H21 : Kmat 2%nat 1%nat = Kmat 1%nat 2%nat).
    { apply Hsym; repeat constructor. }
    assert (H30 : Kmat 3%nat 0%nat = Kmat 0%nat 3%nat).
    { apply Hsym; repeat constructor. }
    assert (H31 : Kmat 3%nat 1%nat = Kmat 1%nat 3%nat).
    { apply Hsym; repeat constructor. }
    assert (H32 : Kmat 3%nat 2%nat = Kmat 2%nat 3%nat).
    { apply Hsym; repeat constructor. }
    assert (Hinner :
      sumN 4%nat (fun i => Jv i * sumN 4%nat (fun j => Kmat i j * Jv j)) =
      (Kmat 0%nat 0%nat * Jv 0%nat * Jv 0%nat
       + Kmat 1%nat 1%nat * Jv 1%nat * Jv 1%nat
       + Kmat 2%nat 2%nat * Jv 2%nat * Jv 2%nat
       + Kmat 3%nat 3%nat * Jv 3%nat * Jv 3%nat
       + 2 * (Kmat 0%nat 1%nat * Jv 0%nat * Jv 1%nat
              + Kmat 0%nat 2%nat * Jv 0%nat * Jv 2%nat
              + Kmat 0%nat 3%nat * Jv 0%nat * Jv 3%nat
              + Kmat 1%nat 2%nat * Jv 1%nat * Jv 2%nat
              + Kmat 1%nat 3%nat * Jv 1%nat * Jv 3%nat
              + Kmat 2%nat 3%nat * Jv 2%nat * Jv 3%nat))).
    { simpl.
      rewrite H10, H20, H21, H30, H31, H32.
      ring. }
    rewrite Hinner.
    reflexivity.
Qed.
