From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_batch_force (K : nat) (c_w c_pi c_eta : R) (P : Param4) : R :=
  sumN K (fun j => ((c_w * p4_w P j + c_pi * p4_pi P j) + 0 * p4_mu P j) + c_eta * p4_aux P j).

Definition Step02_batch_force_decomp (K : nat) (c_w c_pi c_eta : R) (P : Param4) : R :=
  c_w * sumN K (p4_w P) + c_pi * sumN K (p4_pi P) + 0 * sumN K (p4_mu P) + c_eta * sumN K (p4_aux P).

Theorem v0039_step02_dirac_embedding_and_td_decomp :
  forall (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (K : nat) (c_w c_pi c_eta : R) (P : Param4),
    0 < INR N ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (Step02_batch_force K c_w c_pi c_eta P = Step02_batch_force_decomp K c_w c_pi c_eta P).
Proof.
  intros t1 t2 G N gamma phi w w_R s s_next K c_w c_pi c_eta P HN.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold Step02_batch_force, Step02_batch_force_decomp.
    repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    ring.
Qed.
