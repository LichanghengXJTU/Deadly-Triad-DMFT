From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_J4 (N : nat) (x : Param4) (q : Vec) (i : nat) : R :=
  match i with
  | O => dot N (p4_w x) q
  | S O => dot N (p4_pi x) q
  | S (S O) => dot N (p4_mu x) q
  | _ => dot N (p4_aux x) q
  end.

Theorem v0235_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q fq : Vec)
         (N : nat) (x : Param4) (K : nat -> nat -> R),
    (forall i j : nat, K i j = K j i) ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
          sumN 4%nat
            (fun i =>
               sumN 4%nat
                 (fun j =>
                    K i j * Step04_J4 N x fq i * Step04_J4 N x fq j))
       = - (1 / 2) *
           (sumN 4%nat
              (fun i =>
                 K i i * Step04_J4 N x fq i * Step04_J4 N x fq i)
            + 2 *
              (K 0%nat 1%nat * Step04_J4 N x fq 0%nat * Step04_J4 N x fq 1%nat
               + K 0%nat 2%nat * Step04_J4 N x fq 0%nat * Step04_J4 N x fq 2%nat
               + K 0%nat 3%nat * Step04_J4 N x fq 0%nat * Step04_J4 N x fq 3%nat
               + K 1%nat 2%nat * Step04_J4 N x fq 1%nat * Step04_J4 N x fq 2%nat
               + K 1%nat 3%nat * Step04_J4 N x fq 1%nat * Step04_J4 N x fq 3%nat
               + K 2%nat 3%nat * Step04_J4 N x fq 2%nat * Step04_J4 N x fq 3%nat))).
Proof.
  intros D K_dim L_mat q fq N x K HKsym.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hpoly :
      sumN 4%nat
        (fun i =>
           sumN 4%nat
             (fun j =>
                K i j * Step04_J4 N x fq i * Step04_J4 N x fq j))
      =
      sumN 4%nat
        (fun i =>
           K i i * Step04_J4 N x fq i * Step04_J4 N x fq i)
      + 2 *
        (K 0%nat 1%nat * Step04_J4 N x fq 0%nat * Step04_J4 N x fq 1%nat
         + K 0%nat 2%nat * Step04_J4 N x fq 0%nat * Step04_J4 N x fq 2%nat
         + K 0%nat 3%nat * Step04_J4 N x fq 0%nat * Step04_J4 N x fq 3%nat
         + K 1%nat 2%nat * Step04_J4 N x fq 1%nat * Step04_J4 N x fq 2%nat
         + K 1%nat 3%nat * Step04_J4 N x fq 1%nat * Step04_J4 N x fq 3%nat
         + K 2%nat 3%nat * Step04_J4 N x fq 2%nat * Step04_J4 N x fq 3%nat)) by
    (cbn [sumN Step04_J4];
     rewrite (HKsym 1%nat 0%nat), (HKsym 2%nat 0%nat), (HKsym 3%nat 0%nat),
             (HKsym 2%nat 1%nat), (HKsym 3%nat 1%nat), (HKsym 3%nat 2%nat);
     ring).
    rewrite Hpoly.
    reflexivity.
Qed.
