From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0244_step04_gaussian_bilinear_expansion :
  forall (D K_dim n : nat) (L_mat : Mat) (q J : Vec) (Kmat : Mat),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) * sumN n (fun i => J i * sumN n (fun j => Kmat i j * J j))
      = - (1 / 2) * sumN n (fun i => sumN n (fun j => Kmat i j * J i * J j)).
Proof.
  intros D K_dim n L_mat q J Kmat.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hinner :
      forall i : nat,
        J i * sumN n (fun j : nat => Kmat i j * J j)
        = sumN n (fun j : nat => Kmat i j * J i * J j)).
    { intros i.
      rewrite <- (sumN_scale_l n (J i) (fun j : nat => Kmat i j * J j)).
      apply sumN_ext.
      intros j Hj.
      ring.
    }
    rewrite (sumN_ext
      n
      (fun i : nat => J i * sumN n (fun j : nat => Kmat i j * J j))
      (fun i : nat => sumN n (fun j : nat => Kmat i j * J i * J j))
      (fun i _ => Hinner i)).
    reflexivity.
Qed.
