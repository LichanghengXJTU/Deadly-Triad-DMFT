From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_scalar (J0 J1 J2 J3 : R) (i : nat) : R :=
  match i with
  | O => J0
  | S O => J1
  | S (S O) => J2
  | _ => J3
  end.

Theorem v0260_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kmat : Mat) (J0 J1 J2 J3 : R),
    (forall i j : nat, Kmat i j = Kmat j i) ->
    (- (1 / 2) * sumN K_dim
         (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
         sumN 4%nat
           (fun i : nat =>
              sumN 4%nat
                (fun j : nat =>
                   Kmat i j * step04_scalar J0 J1 J2 J3 i * step04_scalar J0 J1 J2 J3 j))
       = (- (1 / 2) * Kmat 0%nat 0%nat * J0 * J0
          - (1 / 2) * Kmat 1%nat 1%nat * J1 * J1
          - (1 / 2) * Kmat 2%nat 2%nat * J2 * J2
          - (1 / 2) * Kmat 3%nat 3%nat * J3 * J3
          - Kmat 0%nat 1%nat * J0 * J1
          - Kmat 0%nat 2%nat * J0 * J2
          - Kmat 0%nat 3%nat * J0 * J3
          - Kmat 1%nat 2%nat * J1 * J2
          - Kmat 1%nat 3%nat * J1 * J3
          - Kmat 2%nat 3%nat * J2 * J3)).
Proof.
  intros D K_dim L_mat q Kmat J0 J1 J2 J3 Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold step04_scalar.
    repeat (cbn [sumN]).
    rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 2%nat 1%nat),
            (Hsym 3%nat 0%nat), (Hsym 3%nat 1%nat), (Hsym 3%nat 2%nat).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
