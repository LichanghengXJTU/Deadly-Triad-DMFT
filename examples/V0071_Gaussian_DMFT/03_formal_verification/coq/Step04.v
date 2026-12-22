From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_vec3 (x y z : R) : Vec :=
  fun i =>
    match i with
    | O => x
    | S O => y
    | S (S O) => z
    | _ => 0
    end.

Definition step04_K3 (a b c d e f : R) : Mat :=
  fun i j =>
    match i with
    | O =>
        match j with
        | O => a
        | S O => b
        | S (S O) => c
        | _ => 0
        end
    | S O =>
        match j with
        | O => b
        | S O => d
        | S (S O) => e
        | _ => 0
        end
    | S (S O) =>
        match j with
        | O => c
        | S O => e
        | S (S O) => f
        | _ => 0
        end
    | _ => 0
    end.

Definition step04_bilin3 (K : Mat) (J : Vec) : R :=
  sumN 3 (fun i => J i * sumN 3 (fun j => K i j * J j)).

Theorem v0071_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (J1 J2 J3 K11 K12 K13 K22 K23 K33 : R),
    ( - (1 / 2) *
        sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) *
        quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) *
        step04_bilin3
          (step04_K3 K11 K12 K13 K22 K23 K33)
          (step04_vec3 J1 J2 J3)
      = - (1 / 2) *
        (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2
         + 2 * K12 * J1 * J2 + 2 * K13 * J1 * J3
         + 2 * K23 * J2 * J3) ).
Proof.
  intros D K_dim L_mat q J1 J2 J3 K11 K12 K13 K22 K23 K33.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_bilin3, step04_K3, step04_vec3.
    cbn [sumN].
    ring.
Qed.
