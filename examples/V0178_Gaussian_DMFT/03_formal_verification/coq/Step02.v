From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0178_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_f eta_mu rho Delta k_a sig_pi R_act phi_s psi_s psi_next
          iprime f_eta f_eta_next theta_pi_val theta_mu_val : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\ 
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\ 
    (((eta_w / (INR B * sqrt (INR N))) * (rho * Delta * phi_s) +
      (eta_pi / (INR B * sqrt (INR M))) * (k_a * force_pi sig_pi rho Delta R_act * psi_s) +
      (eta_f / (INR B * sqrt (INR M))) * ((iprime + gamma * rho * f_eta - f_eta_next) * psi_next) +
      eta_mu * (theta_pi_val - theta_mu_val))
     =
     (eta_w * (rho * Delta * phi_s) / (INR B * sqrt (INR N)) +
      eta_pi * (k_a * force_pi sig_pi rho Delta R_act * psi_s) / (INR B * sqrt (INR M)) +
      eta_f * ((iprime + gamma * rho * f_eta - f_eta_next) * psi_next) / (INR B * sqrt (INR M)) +
      eta_mu * (theta_pi_val - theta_mu_val))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma phi w w_R s s_next
         eta_w eta_pi eta_f eta_mu rho Delta k_a sig_pi R_act phi_s psi_s psi_next
         iprime f_eta f_eta_next theta_pi_val theta_mu_val HN HM HB Hsigpos.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HBnz : INR B <> 0) by (intro H; lra).
    assert (HBN : INR B * sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
    assert (HBM : INR B * sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
    assert (Hsig : sig_pi <> 0) by (intro H; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; nra).
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
