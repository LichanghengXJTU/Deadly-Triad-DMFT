From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0005_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L : nat -> nat -> R) (q : nat -> R)
         (Kmat : nat -> nat -> R) (Jvec : nat -> R),
    (forall b c : nat, Kmat b c = Kmat c b) ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L) q)
    /\
    (- (1 / 2) * sumN 3%nat (fun b => sumN 3%nat (fun c => Kmat b c * Jvec b * Jvec c))
       = - (1 / 2) *
           (Kmat 0%nat 0%nat * (Jvec 0%nat * Jvec 0%nat)
            + Kmat 1%nat 1%nat * (Jvec 1%nat * Jvec 1%nat)
            + Kmat 2%nat 2%nat * (Jvec 2%nat * Jvec 2%nat)
            + 2 * Kmat 0%nat 1%nat * (Jvec 0%nat * Jvec 1%nat)
            + 2 * Kmat 0%nat 2%nat * (Jvec 0%nat * Jvec 2%nat)
            + 2 * Kmat 1%nat 2%nat * (Jvec 1%nat * Jvec 2%nat))).
Proof.
  intros D K_dim L q Kmat Jvec Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L q).
  - apply (f_equal (fun x : R => - (1 / 2) * x)).
    simpl.
    assert (H10 : Kmat 1%nat 0%nat = Kmat 0%nat 1%nat) by exact (Hsym 1%nat 0%nat).
    assert (H20 : Kmat 2%nat 0%nat = Kmat 0%nat 2%nat) by exact (Hsym 2%nat 0%nat).
    assert (H21 : Kmat 2%nat 1%nat = Kmat 1%nat 2%nat) by exact (Hsym 2%nat 1%nat).
    rewrite H10, H20, H21.
    ring.
Qed.
