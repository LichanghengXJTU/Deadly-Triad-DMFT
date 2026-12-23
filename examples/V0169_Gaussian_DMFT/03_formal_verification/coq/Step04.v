From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0169_step04_gaussian_bilinear_expansion :
  forall (p : Param4) (D K_dim : nat) (L_mat Kmat : Mat),
    (forall i j : nat, Kmat i j = Kmat j i) ->
    ( - (1 / 2) *
        sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * p4_w p i)) ^ 2)
      = - (1 / 2) *
        quad_form D (mat_mul_gram D K_dim L_mat) (p4_w p) )
    /\
    ( dot 4%nat (p4_aux p)
          (fun i => sumN 4%nat (fun j => Kmat i j * p4_aux p j))
      = Kmat 0%nat 0%nat * (p4_aux p 0%nat) ^ 2
        + Kmat 1%nat 1%nat * (p4_aux p 1%nat) ^ 2
        + Kmat 2%nat 2%nat * (p4_aux p 2%nat) ^ 2
        + Kmat 3%nat 3%nat * (p4_aux p 3%nat) ^ 2
        + 2 * Kmat 0%nat 1%nat * p4_aux p 0%nat * p4_aux p 1%nat
        + 2 * Kmat 0%nat 2%nat * p4_aux p 0%nat * p4_aux p 2%nat
        + 2 * Kmat 0%nat 3%nat * p4_aux p 0%nat * p4_aux p 3%nat
        + 2 * Kmat 1%nat 2%nat * p4_aux p 1%nat * p4_aux p 2%nat
        + 2 * Kmat 1%nat 3%nat * p4_aux p 1%nat * p4_aux p 3%nat
        + 2 * Kmat 2%nat 3%nat * p4_aux p 2%nat * p4_aux p 3%nat ).
Proof.
  intros p D K_dim L_mat Kmat Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat (p4_w p)).
  - unfold dot.
    simpl.
    assert (H10 : Kmat 1%nat 0%nat = Kmat 0%nat 1%nat) by exact (Hsym 1%nat 0%nat).
    assert (H20 : Kmat 2%nat 0%nat = Kmat 0%nat 2%nat) by exact (Hsym 2%nat 0%nat).
    assert (H30 : Kmat 3%nat 0%nat = Kmat 0%nat 3%nat) by exact (Hsym 3%nat 0%nat).
    assert (H21 : Kmat 2%nat 1%nat = Kmat 1%nat 2%nat) by exact (Hsym 2%nat 1%nat).
    assert (H31 : Kmat 3%nat 1%nat = Kmat 1%nat 3%nat) by exact (Hsym 3%nat 1%nat).
    assert (H32 : Kmat 3%nat 2%nat = Kmat 2%nat 3%nat) by exact (Hsym 3%nat 2%nat).
    rewrite H10, H20, H30, H21, H31, H32.
    ring.
Qed.
