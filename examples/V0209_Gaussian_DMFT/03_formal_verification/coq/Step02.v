From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0209_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma eta_w eta_pi B sig_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (k_c k_a rho Delta tau phi_s psi_s : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (B * (eta_w / (B * sqrt (INR N))) = eta_w / sqrt (INR N)) /\
    (sqrt B * (sqrt B * (eta_w / (B * sqrt (INR N)))) = eta_w / sqrt (INR N)) /\
    (B * (eta_pi / (B * sqrt (INR M))) = eta_pi / sqrt (INR M)) /\
    (sqrt B * (sqrt B * (eta_pi / (B * sqrt (INR M)))) = eta_pi / sqrt (INR M)) /\
    (B * (eta_w / (B * sqrt (INR N))) * k_c * rho * Delta * phi_s =
      (eta_w * k_c * rho * Delta * phi_s) / sqrt (INR N)) /\
    (sqrt B * (sqrt B * (eta_w / (B * sqrt (INR N)))) * k_c * rho * Delta * phi_s =
      (eta_w * k_c * rho * Delta * phi_s) / sqrt (INR N)) /\
    (B * (eta_pi / (B * sqrt (INR M))) * k_a * rho * Delta * (tau / sig_pi ^ 2) * psi_s =
      (eta_pi * k_a * rho * Delta * tau * psi_s) / (sqrt (INR M) * sig_pi ^ 2)) /\
    (sqrt B * (sqrt B * (eta_pi / (B * sqrt (INR M)))) * k_a * rho * Delta * (tau / sig_pi ^ 2) * psi_s =
      (eta_pi * k_a * rho * Delta * tau * psi_s) / (sqrt (INR M) * sig_pi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi B sig_pi phi w w_R s s_next
         k_c k_a rho Delta tau phi_s psi_s HN HM HB Hsig.
  assert (HsqB : sqrt B * sqrt B = B) by (apply sqrt_sqrt; lra).
  assert (HBnz : B <> 0) by lra.
  assert (HNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HBNnz : B * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  assert (HBMnz : B * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  assert (Hspnz : sig_pi <> 0) by lra.
  assert (Hsp2nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - rewrite <- (Rmult_assoc (sqrt B) (sqrt B) (eta_w / (B * sqrt (INR N)))).
    rewrite HsqB.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - rewrite <- (Rmult_assoc (sqrt B) (sqrt B) (eta_pi / (B * sqrt (INR M)))).
    rewrite HsqB.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - rewrite <- (Rmult_assoc (sqrt B) (sqrt B) (eta_w / (B * sqrt (INR N)))).
    rewrite HsqB.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
  - rewrite <- (Rmult_assoc (sqrt B) (sqrt B) (eta_pi / (B * sqrt (INR M)))).
    rewrite HsqB.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; try lra; try nra;
           try (apply sqrt_lt_R0; lra)).
Qed.
