From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0204_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kmat Lmat2 Mmat : Mat)
         (Jphi Jpsi Jphi' : Vec),
    - (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) *
        sumN K_dim (fun a : nat =>
          sumN K_dim (fun b : nat =>
            Kmat a b * (Jphi a * Jphi b + Jpsi a * Jpsi b)
            + Lmat2 a b * (Jphi' a * Jphi' b)
            + 2 * (Mmat a b * (Jphi a * Jphi' b))))
      = - (1 / 2) *
          (sumN K_dim (fun a : nat =>
             sumN K_dim (fun b : nat => Kmat a b * (Jphi a * Jphi b)))
           + sumN K_dim (fun a : nat =>
               sumN K_dim (fun b : nat => Kmat a b * (Jpsi a * Jpsi b)))
           + sumN K_dim (fun a : nat =>
               sumN K_dim (fun b : nat => Lmat2 a b * (Jphi' a * Jphi' b)))
           + 2 * sumN K_dim (fun a : nat =>
               sumN K_dim (fun b : nat => Mmat a b * (Jphi a * Jphi' b)))).
Proof.
  intros D K_dim L_mat q Kmat Lmat2 Mmat Jphi Jpsi Jphi'.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hinner :
      sumN K_dim
        (fun a : nat =>
          sumN K_dim
            (fun b : nat =>
              Kmat a b * (Jphi a * Jphi b + Jpsi a * Jpsi b)
              + Lmat2 a b * (Jphi' a * Jphi' b)
              + 2 * (Mmat a b * (Jphi a * Jphi' b)))) =
      sumN K_dim
        (fun a : nat =>
          sumN K_dim (fun b : nat => Kmat a b * (Jphi a * Jphi b)))
        + sumN K_dim
            (fun a : nat =>
              sumN K_dim (fun b : nat => Kmat a b * (Jpsi a * Jpsi b)))
        + sumN K_dim
            (fun a : nat =>
              sumN K_dim (fun b : nat => Lmat2 a b * (Jphi' a * Jphi' b)))
        + 2 * sumN K_dim
              (fun a : nat =>
                sumN K_dim (fun b : nat => Mmat a b * (Jphi a * Jphi' b)))).
    {
      rewrite <- (sumN_scale_l K_dim 2
        (fun a : nat =>
          sumN K_dim (fun b : nat => Mmat a b * (Jphi a * Jphi' b)))).
      rewrite <- (sumN_plus K_dim
        (fun a : nat =>
          sumN K_dim (fun b : nat => Kmat a b * (Jphi a * Jphi b)))
        (fun a : nat =>
          sumN K_dim (fun b : nat => Kmat a b * (Jpsi a * Jpsi b)))).
      rewrite <- (sumN_plus K_dim
        (fun a : nat =>
          sumN K_dim (fun b : nat => Kmat a b * (Jphi a * Jphi b)) +
          sumN K_dim (fun b : nat => Kmat a b * (Jpsi a * Jpsi b)))
        (fun a : nat =>
          sumN K_dim (fun b : nat => Lmat2 a b * (Jphi' a * Jphi' b)))).
      rewrite <- (sumN_plus K_dim
        (fun a : nat =>
          sumN K_dim (fun b : nat => Kmat a b * (Jphi a * Jphi b)) +
          sumN K_dim (fun b : nat => Kmat a b * (Jpsi a * Jpsi b)) +
          sumN K_dim (fun b : nat => Lmat2 a b * (Jphi' a * Jphi' b)))
        (fun a : nat =>
          2 * sumN K_dim (fun b : nat => Mmat a b * (Jphi a * Jphi' b)))).
      apply sumN_ext; intros a Ha.
      rewrite <- (sumN_scale_l K_dim 2
        (fun b : nat => Mmat a b * (Jphi a * Jphi' b))).
      rewrite <- (sumN_plus K_dim
        (fun b : nat => Kmat a b * (Jphi a * Jphi b))
        (fun b : nat => Kmat a b * (Jpsi a * Jpsi b))).
      rewrite <- (sumN_plus K_dim
        (fun b : nat =>
          Kmat a b * (Jphi a * Jphi b) +
          Kmat a b * (Jpsi a * Jpsi b))
        (fun b : nat => Lmat2 a b * (Jphi' a * Jphi' b))).
      rewrite <- (sumN_plus K_dim
        (fun b : nat =>
          Kmat a b * (Jphi a * Jphi b) +
          Kmat a b * (Jpsi a * Jpsi b) +
          Lmat2 a b * (Jphi' a * Jphi' b))
        (fun b : nat => 2 * (Mmat a b * (Jphi a * Jphi' b)))).
      apply sumN_ext; intros b Hb.
      ring.
    }
    rewrite Hinner.
    reflexivity.
Qed.
