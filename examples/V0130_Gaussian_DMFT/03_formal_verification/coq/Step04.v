From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_mat_bilin (N : nat) (A : Mat) (u v : Vec) : R :=
  dot N u (fun i => sumN N (fun j => A i j * v j)).

Definition step04_bilinear_compact (N : nat) (KB : KernelBlocks)
    (j1 j2 j3 j4 : Vec) : R :=
  - (1 / 2) *
    (step04_mat_bilin N (mat_pp KB) j1 j1
     + step04_mat_bilin N (mat_p'p' KB) j2 j2
     + step04_mat_bilin N (mat_ss KB) j3 j3
     + step04_mat_bilin N (mat_ss KB) j4 j4
     + 2 * step04_mat_bilin N (mat_pp' KB) j1 j2
     + 2 * step04_mat_bilin N (mat_ss KB) j3 j4).

Definition step04_bilinear_expanded (N : nat) (KB : KernelBlocks)
    (j1 j2 j3 j4 : Vec) : R :=
  - (1 / 2) * step04_mat_bilin N (mat_pp KB) j1 j1
  - (1 / 2) * step04_mat_bilin N (mat_p'p' KB) j2 j2
  - (1 / 2) * step04_mat_bilin N (mat_ss KB) j3 j3
  - (1 / 2) * step04_mat_bilin N (mat_ss KB) j4 j4
  - step04_mat_bilin N (mat_pp' KB) j1 j2
  - step04_mat_bilin N (mat_ss KB) j3 j4.

Theorem v0130_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (KB : KernelBlocks) (j1 j2 j3 j4 : Vec),
    (- (1 / 2) * sumN K_dim
         (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (step04_bilinear_compact N KB j1 j2 j3 j4 =
     step04_bilinear_expanded N KB j1 j2 j3 j4).
Proof.
  intros D K_dim L_mat q N KB j1 j2 j3 j4.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold step04_bilinear_compact, step04_bilinear_expanded.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
