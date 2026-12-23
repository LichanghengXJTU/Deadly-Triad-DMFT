From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_K3 (K11 K12 K22 K33 : R) : Mat :=
  fun i j : nat =>
    match i with
    | O => match j with O => K11 | S O => K12 | _ => 0 end
    | S O => match j with O => K12 | S O => K22 | _ => 0 end
    | S (S O) => match j with S (S O) => K33 | _ => 0 end
    | _ => 0
    end.

Theorem v0185_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (J : Vec) (K11 K12 K22 K33 : R),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) *
        sumN 3%nat (fun i =>
          sumN 3%nat (fun j =>
            Step04_K3 K11 K12 K22 K33 i j * J i * J j))
      = - (1 / 2) *
          (K11 * J 0%nat * J 0%nat
           + K22 * J 1%nat * J 1%nat
           + K33 * J 2%nat * J 2%nat
           + 2 * K12 * J 0%nat * J 1%nat).
Proof.
  intros D K_dim L_mat q J K11 K12 K22 K33.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hbil :
      sumN 3%nat (fun i =>
        sumN 3%nat (fun j =>
          Step04_K3 K11 K12 K22 K33 i j * J i * J j))
      = K11 * J 0%nat * J 0%nat
        + K22 * J 1%nat * J 1%nat
        + K33 * J 2%nat * J 2%nat
        + 2 * K12 * J 0%nat * J 1%nat).
    { cbn [sumN Step04_K3]. ring. }
    rewrite Hbil. reflexivity.
Qed.
