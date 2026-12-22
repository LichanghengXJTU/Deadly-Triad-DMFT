From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_comp (p : Param4) : Vec :=
  fun i : nat =>
    match i with
    | 0%nat => p4_w p 0%nat
    | 1%nat => p4_pi p 0%nat
    | 2%nat => p4_mu p 0%nat
    | _ => p4_aux p 0%nat
    end.

Theorem v0038_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (p : Param4) (Kmat : Mat),
    (forall i j : nat, Kmat i j = Kmat j i) ->
    (- (1 / 2) * sumN K_dim (fun k : nat =>
       (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       dot 4%nat (step04_comp p)
         (fun i : nat =>
            sumN 4%nat (fun j : nat => Kmat i j * step04_comp p j))
     = - (1 / 2) *
       ( Kmat 0%nat 0%nat * (p4_w p 0%nat * p4_w p 0%nat)
       + Kmat 1%nat 1%nat * (p4_pi p 0%nat * p4_pi p 0%nat)
       + Kmat 2%nat 2%nat * (p4_mu p 0%nat * p4_mu p 0%nat)
       + Kmat 3%nat 3%nat * (p4_aux p 0%nat * p4_aux p 0%nat)
       + 2 * Kmat 0%nat 1%nat * (p4_w p 0%nat * p4_pi p 0%nat)
       + 2 * Kmat 0%nat 2%nat * (p4_w p 0%nat * p4_mu p 0%nat)
       + 2 * Kmat 0%nat 3%nat * (p4_w p 0%nat * p4_aux p 0%nat)
       + 2 * Kmat 1%nat 2%nat * (p4_pi p 0%nat * p4_mu p 0%nat)
       + 2 * Kmat 1%nat 3%nat * (p4_pi p 0%nat * p4_aux p 0%nat)
       + 2 * Kmat 2%nat 3%nat * (p4_mu p 0%nat * p4_aux p 0%nat))).
Proof.
  intros D K_dim L_mat q p Kmat Hsym.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hsum :
       dot 4%nat (step04_comp p)
         (fun i : nat =>
            sumN 4%nat (fun j : nat => Kmat i j * step04_comp p j))
       =
       ( Kmat 0%nat 0%nat * (p4_w p 0%nat * p4_w p 0%nat)
       + Kmat 1%nat 1%nat * (p4_pi p 0%nat * p4_pi p 0%nat)
       + Kmat 2%nat 2%nat * (p4_mu p 0%nat * p4_mu p 0%nat)
       + Kmat 3%nat 3%nat * (p4_aux p 0%nat * p4_aux p 0%nat)
       + 2 * Kmat 0%nat 1%nat * (p4_w p 0%nat * p4_pi p 0%nat)
       + 2 * Kmat 0%nat 2%nat * (p4_w p 0%nat * p4_mu p 0%nat)
       + 2 * Kmat 0%nat 3%nat * (p4_w p 0%nat * p4_aux p 0%nat)
       + 2 * Kmat 1%nat 2%nat * (p4_pi p 0%nat * p4_mu p 0%nat)
       + 2 * Kmat 1%nat 3%nat * (p4_pi p 0%nat * p4_aux p 0%nat)
       + 2 * Kmat 2%nat 3%nat * (p4_mu p 0%nat * p4_aux p 0%nat))).
    { unfold dot, step04_comp. simpl.
      rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 3%nat 0%nat),
              (Hsym 2%nat 1%nat), (Hsym 3%nat 1%nat), (Hsym 3%nat 2%nat).
      ring. }
    rewrite Hsum. reflexivity.
Qed.
