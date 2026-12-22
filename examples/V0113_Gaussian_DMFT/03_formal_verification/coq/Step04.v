From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0113_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (B N : nat) (K : nat -> nat -> R) (J : nat -> Vec),
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( sumN B (fun b => sumN B (fun c => K b c * dot N (J b) (J c)))
      = sumN B (fun b => sumN N (fun j => J b j * sumN B (fun c => K b c * J c j))) ).
Proof.
  intros D K_dim L_mat q B N K J.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - apply sumN_ext; intros b Hb.
    unfold dot.
    transitivity (sumN N (fun j => sumN B (fun c => K b c * (J b j * J c j)))).
    + transitivity (sumN B (fun c => sumN N (fun j => K b c * (J b j * J c j)))).
      * apply sumN_ext; intros c Hc.
        rewrite <- (sumN_scale_l N (K b c) (fun j => J b j * J c j)).
        reflexivity.
      * exact (sumN_comm B N (fun c j => K b c * (J b j * J c j))).
    + apply sumN_ext; intros j Hj.
      transitivity (sumN B (fun c => J b j * (K b c * J c j))).
      * apply sumN_ext; intros c Hc; ring.
      * apply sumN_scale_l.
Qed.
