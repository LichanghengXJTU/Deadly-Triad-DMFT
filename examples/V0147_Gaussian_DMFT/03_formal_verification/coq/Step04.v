From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_current4 (N : nat) (p : Param4) (r : Vec) : Vec :=
  fun i =>
    match i with
    | O => dot N (p4_w p) r
    | S O => dot N (p4_pi p) r
    | S (S O) => dot N (p4_mu p) r
    | S (S (S O)) => dot N (p4_aux p) r
    | _ => 0
    end.

Theorem v0147_step04_gaussian_bilinear_expansion :
  forall (D K : nat) (Lmat : Mat) (Q : Vec)
         (N : nat) (p : Param4) (r : Vec) (G : Mat),
    (forall i j : nat, (i < 4)%nat -> (j < 4)%nat -> G i j = G j i) ->
    ( - (1 / 2) * sumN K (fun k => (sumN D (fun i => Lmat i k * Q i)) ^ 2%nat)
      = - (1 / 2) * quad_form D (mat_mul_gram D K Lmat) Q )
    /\
    ( - (1 / 2) *
        sumN 4%nat (fun i => step04_current4 N p r i *
          sumN 4%nat (fun j => G i j * step04_current4 N p r j))
      = - (1 / 2) *
        (G 0%nat 0%nat * (step04_current4 N p r 0%nat) ^ 2%nat
       + 2 * G 0%nat 1%nat * step04_current4 N p r 0%nat * step04_current4 N p r 1%nat
       + 2 * G 0%nat 2%nat * step04_current4 N p r 0%nat * step04_current4 N p r 2%nat
       + 2 * G 0%nat 3%nat * step04_current4 N p r 0%nat * step04_current4 N p r 3%nat
       + G 1%nat 1%nat * (step04_current4 N p r 1%nat) ^ 2%nat
       + 2 * G 1%nat 2%nat * step04_current4 N p r 1%nat * step04_current4 N p r 2%nat
       + 2 * G 1%nat 3%nat * step04_current4 N p r 1%nat * step04_current4 N p r 3%nat
       + G 2%nat 2%nat * (step04_current4 N p r 2%nat) ^ 2%nat
       + 2 * G 2%nat 3%nat * step04_current4 N p r 2%nat * step04_current4 N p r 3%nat
       + G 3%nat 3%nat * (step04_current4 N p r 3%nat) ^ 2%nat) ).
Proof.
  intros D K Lmat Q N p r G Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - remember (step04_current4 N p r) as J eqn:HJ.
    assert (Hflatten :
      sumN 4%nat (fun i => J i * sumN 4%nat (fun j => G i j * J j)) =
      sumN 4%nat (fun i => sumN 4%nat (fun j => G i j * J i * J j))).
    { apply sumN_ext; intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring. }
    rewrite Hflatten.
    assert (H10 : G 1%nat 0%nat = G 0%nat 1%nat) by (apply Hsym; repeat constructor).
    assert (H20 : G 2%nat 0%nat = G 0%nat 2%nat) by (apply Hsym; repeat constructor).
    assert (H21 : G 2%nat 1%nat = G 1%nat 2%nat) by (apply Hsym; repeat constructor).
    assert (H30 : G 3%nat 0%nat = G 0%nat 3%nat) by (apply Hsym; repeat constructor).
    assert (H31 : G 3%nat 1%nat = G 1%nat 3%nat) by (apply Hsym; repeat constructor).
    assert (H32 : G 3%nat 2%nat = G 2%nat 3%nat) by (apply Hsym; repeat constructor).
    assert (Hinner :
      sumN 4%nat (fun i => sumN 4%nat (fun j => G i j * J i * J j)) =
      G 0%nat 0%nat * J 0%nat ^ 2%nat
      + 2 * G 0%nat 1%nat * J 0%nat * J 1%nat
      + 2 * G 0%nat 2%nat * J 0%nat * J 2%nat
      + 2 * G 0%nat 3%nat * J 0%nat * J 3%nat
      + G 1%nat 1%nat * J 1%nat ^ 2%nat
      + 2 * G 1%nat 2%nat * J 1%nat * J 2%nat
      + 2 * G 1%nat 3%nat * J 1%nat * J 3%nat
      + G 2%nat 2%nat * J 2%nat ^ 2%nat
      + 2 * G 2%nat 3%nat * J 2%nat * J 3%nat
      + G 3%nat 3%nat * J 3%nat ^ 2%nat).
    { simpl.
      rewrite H10, H20, H21, H30, H31, H32.
      ring. }
    rewrite Hinner.
    reflexivity.
Qed.
