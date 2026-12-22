From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_current4 (n : nat) (P : Param4) : Vec :=
  fun i =>
    match i with
    | 0%nat => p4_w P n
    | 1%nat => p4_pi P n
    | 2%nat => p4_mu P n
    | _ => p4_aux P n
    end.

Theorem v0066_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kstar : nat -> nat -> R) (P : Param4) (n : nat),
    (forall i j, Kstar i j = Kstar j i) ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\ (dot 4%nat (fun i => sumN 4%nat (fun j => Kstar i j * step04_current4 n P j))
              (step04_current4 n P)
        =
        Kstar 0%nat 0%nat * step04_current4 n P 0%nat * step04_current4 n P 0%nat
        + Kstar 1%nat 1%nat * step04_current4 n P 1%nat * step04_current4 n P 1%nat
        + Kstar 2%nat 2%nat * step04_current4 n P 2%nat * step04_current4 n P 2%nat
        + Kstar 3%nat 3%nat * step04_current4 n P 3%nat * step04_current4 n P 3%nat
        + 2 * (Kstar 0%nat 1%nat * step04_current4 n P 0%nat * step04_current4 n P 1%nat
             + Kstar 0%nat 2%nat * step04_current4 n P 0%nat * step04_current4 n P 2%nat
             + Kstar 0%nat 3%nat * step04_current4 n P 0%nat * step04_current4 n P 3%nat
             + Kstar 1%nat 2%nat * step04_current4 n P 1%nat * step04_current4 n P 2%nat
             + Kstar 1%nat 3%nat * step04_current4 n P 1%nat * step04_current4 n P 3%nat
             + Kstar 2%nat 3%nat * step04_current4 n P 2%nat * step04_current4 n P 3%nat)).
Proof.
  intros D K_dim L_mat q Kstar P n Hsym.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (H10 : Kstar 1%nat 0%nat = Kstar 0%nat 1%nat) by (apply Hsym).
    assert (H20 : Kstar 2%nat 0%nat = Kstar 0%nat 2%nat) by (apply Hsym).
    assert (H21 : Kstar 2%nat 1%nat = Kstar 1%nat 2%nat) by (apply Hsym).
    assert (H30 : Kstar 3%nat 0%nat = Kstar 0%nat 3%nat) by (apply Hsym).
    assert (H31 : Kstar 3%nat 1%nat = Kstar 1%nat 3%nat) by (apply Hsym).
    assert (H32 : Kstar 3%nat 2%nat = Kstar 2%nat 3%nat) by (apply Hsym).
    unfold dot.
    cbn [sumN].
    rewrite H10, H20, H21, H30, H31, H32.
    ring.
Qed.
