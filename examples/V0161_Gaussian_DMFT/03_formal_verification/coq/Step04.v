From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0161_step04_gaussian_bilinear_expansion :
  forall (D K_dim N : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (p : Param3) (k11 k12 k13 k22 k23 k33 : R),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       (dot N (p_w p) (p_w p) * k11
        + dot N (p_pi p) (p_pi p) * k22
        + dot N (p_mu p) (p_mu p) * k33
        + 2 * dot N (p_w p) (p_pi p) * k12
        + 2 * dot N (p_w p) (p_mu p) * k13
        + 2 * dot N (p_pi p) (p_mu p) * k23)
     = - (1 / 2) * dot N (p_w p) (p_w p) * k11
       - (1 / 2) * dot N (p_pi p) (p_pi p) * k22
       - (1 / 2) * dot N (p_mu p) (p_mu p) * k33
       - dot N (p_w p) (p_pi p) * k12
       - dot N (p_w p) (p_mu p) * k13
       - dot N (p_pi p) (p_mu p) * k23).
Proof.
  intros D K_dim N L_mat q p k11 k12 k13 k22 k23 k33.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - field; repeat split; try lra; try nra.
Qed.
