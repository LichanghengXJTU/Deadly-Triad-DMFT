From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0044_step04_gaussian_bilinear_expansion :
  forall (D K_dim n : nat) (L_mat : Mat) (q : Vec)
         (J1 J2 J3 : Vec)
         (K11 K12 K13 K22 K23 K33 : R),
  (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
   = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (- (1 / 2) *
       (K11 * dot n J1 J1 + 2 * K12 * dot n J1 J2
        + 2 * K13 * dot n J1 J3 + K22 * dot n J2 J2
        + 2 * K23 * dot n J2 J3 + K33 * dot n J3 J3)
   = sumN n (fun i =>
       - (1 / 2) *
         (K11 * (J1 i * J1 i)
          + 2 * K12 * (J1 i * J2 i)
          + 2 * K13 * (J1 i * J3 i)
          + K22 * (J2 i * J2 i)
          + 2 * K23 * (J2 i * J3 i)
          + K33 * (J3 i * J3 i)))).
Proof.
  intros D K_dim n L_mat q J1 J2 J3 K11 K12 K13 K22 K23 K33.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold dot.
    rewrite sumN_scale_l.
    repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    ring.
Qed.
