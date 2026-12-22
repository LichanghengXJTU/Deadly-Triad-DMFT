From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0009_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_mu F_w F_pi F_mu : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                        gamma * dot N w (phi s_next))) /\
    ((eta_w / (INR B * sqrt (INR N))) * INR B * F_w +
     (eta_pi / (INR B * sqrt (INR M))) * INR B * F_pi +
     (eta_mu / (INR B * sqrt (INR M))) * INR B * F_mu =
     eta_w * F_w / sqrt (INR N) +
     eta_pi * F_pi / sqrt (INR M) +
     eta_mu * F_mu / sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma phi w w_R s s_next
         eta_w eta_pi eta_mu F_w F_pi F_mu HN HM HB.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try lra; try (apply Rgt_not_eq; lra); try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [lra | apply sqrt_lt_R0; lra]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [apply sqrt_lt_R0; lra | lra]).
Qed.
