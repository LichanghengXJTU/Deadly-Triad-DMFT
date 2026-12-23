From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_v0188_step04_K (K11 K12 K22 K33 K34 K44 : R) : Mat :=
  fun i j =>
    match i, j with
    | 0%nat, 0%nat => K11
    | 0%nat, 1%nat => K12
    | 1%nat, 0%nat => K12
    | 1%nat, 1%nat => K22
    | 2%nat, 2%nat => K33
    | 2%nat, 3%nat => K34
    | 3%nat, 2%nat => K34
    | 3%nat, 3%nat => K44
    | _, _ => 0%R
    end.

Theorem v0188_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q J : Vec)
         (K11 K12 K22 K33 K34 K44 : R),
    ( - (1 / 2) *
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) *
        quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) *
        dot 4%nat J
          (fun i =>
             sumN 4%nat
               (fun j =>
                  step04_v0188_step04_K K11 K12 K22 K33 K34 K44 i j * J j))
      = - (1 / 2) *
        ( J 0%nat * J 0%nat * K11
          + 2 * J 0%nat * J 1%nat * K12
          + J 1%nat * J 1%nat * K22
          + J 2%nat * J 2%nat * K33
          + 2 * J 2%nat * J 3%nat * K34
          + J 3%nat * J 3%nat * K44 ) ).
Proof.
  intros.
  repeat match goal with | |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - apply Rmult_eq_compat_l.
    unfold dot, step04_v0188_step04_K.
    simpl.
    ring.
Qed.
