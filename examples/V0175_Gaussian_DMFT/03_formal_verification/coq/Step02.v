From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0175_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi eta_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (sig_pi rho Delta R_act k0 Fw theta_mu theta_pi : R)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (INR B * sqrt (INR N))) * (INR B * Fw) =
      eta_w * Fw / sqrt (INR N)) /\
    ((eta_pi / (INR B * sqrt (INR M))) * (INR B * (k0 * force_pi sig_pi rho Delta R_act)) =
      eta_pi * k0 * force_pi sig_pi rho Delta R_act / sqrt (INR M)) /\
    (dirac_eval (theta_mu + eta_mu * (theta_pi - theta_mu)) (fun x => x - theta_mu) =
      eta_mu * (theta_pi - theta_mu)).
Proof.
  intros N M B gamma eta_w eta_pi eta_mu phi w w_R s s_next sig_pi rho Delta R_act k0 Fw theta_mu theta_pi t1 t2 G HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - field; repeat split;
      try lra;
      try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  - field; repeat split;
      try lra;
      try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  - unfold dirac_eval; ring.
Qed.
