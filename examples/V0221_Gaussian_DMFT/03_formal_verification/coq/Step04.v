From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0221_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (KB : KernelBlocks) (u : Vec)
         (Hsym : forall i j, mat_pp KB i j = mat_pp KB j i),
    - (1 / 2) *
      sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
    = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) *
      sumN 3%nat (fun i => sumN 3%nat (fun j => mat_pp KB i j * u i * u j))
    = - (1 / 2) * mat_pp KB 0%nat 0%nat * u 0%nat * u 0%nat
      - mat_pp KB 0%nat 1%nat * u 0%nat * u 1%nat
      - mat_pp KB 0%nat 2%nat * u 0%nat * u 2%nat
      - (1 / 2) * mat_pp KB 1%nat 1%nat * u 1%nat * u 1%nat
      - mat_pp KB 1%nat 2%nat * u 1%nat * u 2%nat
      - (1 / 2) * mat_pp KB 2%nat 2%nat * u 2%nat * u 2%nat.
Proof.
  intros D K_dim L_mat q KB u Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - cbn [sumN].
    rewrite <- (Hsym 0%nat 1%nat).
    rewrite <- (Hsym 0%nat 2%nat).
    rewrite <- (Hsym 1%nat 2%nat).
    field; repeat split; try lra; try nra.
Qed.
