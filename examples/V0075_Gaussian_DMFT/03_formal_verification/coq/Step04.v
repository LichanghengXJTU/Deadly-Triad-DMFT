From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0075_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R)
         (n : nat) (J : nat -> R) (K : nat -> nat -> R),
    (- (1 / 2) * sumN K_dim
       (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN n (fun l => J l * sumN n (fun lp => K l lp * J lp))
      = sumN n (fun l => sumN n (fun lp => K l lp * (J l * J lp)))).
Proof.
  intros D K_dim L_mat q n J K.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - apply sumN_ext.
    intros l Hl.
    rewrite <- (sumN_scale_l n (J l) (fun lp => K l lp * J lp)).
    apply sumN_ext.
    intros lp Hlp.
    ring.
Qed.
