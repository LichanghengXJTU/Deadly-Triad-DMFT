From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0145_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_f eta_mu B_r kc rho Delta phi_s R_act sig_pi h theta_pi theta_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j : nat => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (B_r * sqrt (INR N))) * kc * rho * Delta * phi_s =
      (eta_w * kc * rho * Delta * phi_s) / (B_r * sqrt (INR N))) /\
    ((eta_pi / (B_r * sqrt (INR M))) * force_pi sig_pi rho Delta R_act =
      (eta_pi * rho * Delta * R_act) / (B_r * sqrt (INR M) * sig_pi ^ 2)) /\
    ((eta_f / (B_r * sqrt (INR M))) * h =
      (eta_f * h) / (B_r * sqrt (INR M))) /\
    (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi eta_f eta_mu B_r kc rho Delta phi_s R_act sig_pi h theta_pi theta_mu phi w w_R s s_next HN HM HB Hsig.
  assert (HsqrtN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HsqrtM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination (Y1:=Y1) (Y2:=Y2) t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try lra; try nra; try assumption; try (apply Rgt_not_eq; nra).
  - unfold force_pi; field; repeat split; try lra; try nra; try assumption; try (apply Rgt_not_eq; nra).
  - field; repeat split; try lra; try nra; try assumption; try (apply Rgt_not_eq; nra).
  - ring.
Qed.
