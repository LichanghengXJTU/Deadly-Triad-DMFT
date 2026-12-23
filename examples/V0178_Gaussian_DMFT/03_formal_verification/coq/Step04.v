From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0178_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R)
         (N : nat) (K : nat -> nat -> R) (P : Param4),
    ( - (1 / 2) * sumN K_dim (fun k : nat =>
        (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) *
        ( dot N (fun i : nat => p4_w P i + p4_pi P i)
              (fun i : nat => sumN N (fun j : nat =>
                 K i j * (p4_w P j + p4_pi P j)))
        + dot N (fun i : nat => p4_mu P i + p4_aux P i)
              (fun i : nat => sumN N (fun j : nat =>
                 K i j * (p4_mu P j + p4_aux P j))) )
      = - (1 / 2) *
        ( sumN N (fun i : nat => sumN N (fun j : nat =>
             K i j * (p4_w P i + p4_pi P i) * (p4_w P j + p4_pi P j)))
        + sumN N (fun i : nat => sumN N (fun j : nat =>
             K i j * (p4_mu P i + p4_aux P i) * (p4_mu P j + p4_aux P j))) ) ).
Proof.
  intros D K_dim L_mat q N K P.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hb : forall J : Vec,
        dot N J (fun i : nat => sumN N (fun j : nat => K i j * J j)) =
        sumN N (fun i : nat => sumN N (fun j : nat => K i j * J i * J j))).
    { intros J.
      unfold dot.
      apply sumN_ext.
      intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite (Hb (fun i : nat => p4_w P i + p4_pi P i)).
    rewrite (Hb (fun i : nat => p4_mu P i + p4_aux P i)).
    reflexivity.
Qed.
