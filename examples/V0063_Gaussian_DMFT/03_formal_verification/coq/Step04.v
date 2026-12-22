From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_matvec4 (A : Mat) (u : Vec) : Vec :=
  fun i => sumN 4 (fun j => A i j * u j).

Definition step04_quad4 (A : Mat) (u : Vec) : R :=
  dot 4 u (step04_matvec4 A u).

Definition step04_action4 (A : Mat) (u : Vec) : R :=
  - (1 / 2) * step04_quad4 A u.

Theorem v0063_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kmat : Mat) (J : Vec),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    step04_action4 Kmat J =
      - (1 / 2) * sumN 4 (fun i => sumN 4 (fun j => J i * Kmat i j * J j)).
Proof.
  intros D K_dim L_mat q Kmat J.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_action4, step04_quad4, dot, step04_matvec4.
    assert (H : sumN 4 (fun j => J j * sumN 4 (fun j0 => Kmat j j0 * J j0)) =
                sumN 4 (fun i => sumN 4 (fun j => J i * Kmat i j * J j))).
    { apply sumN_ext; intros i Hi.
      rewrite <- (sumN_scale_l 4 (J i) (fun j => Kmat i j * J j)).
      apply sumN_ext; intros j Hj.
      ring. }
    rewrite H. reflexivity.
Qed.
