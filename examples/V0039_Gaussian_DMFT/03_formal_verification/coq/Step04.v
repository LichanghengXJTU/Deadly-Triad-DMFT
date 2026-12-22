From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_bilin (N : nat) (B : Mat) (u v : Vec) : R :=
  dot N u (fun i => sumN N (fun j => B i j * v j)).

Definition Step04_quad (N : nat) (B : Mat) (u : Vec) : R :=
  Step04_bilin N B u u.

Definition Step04_block_quad (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec) : R :=
  Step04_quad N K00 J0 + 2 * Step04_bilin N K01 J0 J1 + Step04_quad N K11 J1.

Definition Step04_block_quad_explicit (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec) : R :=
  sumN N (fun i => sumN N (fun j => J0 i * (K00 i j * J0 j)))
  + 2 * sumN N (fun i => sumN N (fun j => J0 i * (K01 i j * J1 j)))
  + sumN N (fun i => sumN N (fun j => J1 i * (K11 i j * J1 j))).

Definition Step04_action_GA (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec) (S_kin : R) : R :=
  S_kin - (1 / 2) * Step04_block_quad N K00 K01 K11 J0 J1.

Definition Step04_action_GA_explicit (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec) (S_kin : R) : R :=
  S_kin - (1 / 2) * Step04_block_quad_explicit N K00 K01 K11 J0 J1.

Lemma Step04_bilin_explicit : forall (N : nat) (B : Mat) (u v : Vec),
  Step04_bilin N B u v =
  sumN N (fun i => sumN N (fun j => u i * (B i j * v j))).
Proof.
  intros N B u v.
  unfold Step04_bilin, dot.
  apply sumN_ext.
  intros i Hi.
  rewrite <- (sumN_scale_l N (u i) (fun j => B i j * v j)).
  reflexivity.
Qed.

Lemma Step04_block_quad_expansion : forall (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec),
  Step04_block_quad N K00 K01 K11 J0 J1 =
  Step04_block_quad_explicit N K00 K01 K11 J0 J1.
Proof.
  intros N K00 K01 K11 J0 J1.
  unfold Step04_block_quad, Step04_quad, Step04_block_quad_explicit.
  repeat rewrite Step04_bilin_explicit.
  reflexivity.
Qed.

Lemma Step04_action_GA_expansion :
  forall (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec) (S_kin : R),
    Step04_action_GA N K00 K01 K11 J0 J1 S_kin =
    Step04_action_GA_explicit N K00 K01 K11 J0 J1 S_kin.
Proof.
  intros N K00 K01 K11 J0 J1 S_kin.
  unfold Step04_action_GA, Step04_action_GA_explicit.
  rewrite Step04_block_quad_expansion.
  reflexivity.
Qed.

Theorem v0039_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (K00 K01 K11 : Mat) (J0 J1 : Vec) (S_kin : R),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (Step04_action_GA N K00 K01 K11 J0 J1 S_kin =
     Step04_action_GA_explicit N K00 K01 K11 J0 J1 S_kin).
Proof.
  intros D K_dim L_mat q N K00 K01 K11 J0 J1 S_kin.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - apply Step04_action_GA_expansion.
Qed.
