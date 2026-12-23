From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0196_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi eta_f eta_mu sig_pi : R)
         (p : Param4)
         (phi psi phi_b psi_b : nat -> Vec)
         (rho Delta Ract fstar feta i_next fnext : nat -> R)
         (w_R : Vec)
         (s s_next jw jpi jmu jeta : nat)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
  0 < INR N ->
  0 < INR M ->
  0 < INR B ->
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next - proj_V N phi (p4_w p) s =
      / sqrt (INR N) * (dot N (fun j => w_R j - p4_w p j) (phi s) + gamma * dot N (p4_w p) (phi s_next)))
  /\ ((eta_w / (INR B * sqrt (INR N))) * (INR B * sqrt (INR N)) = eta_w)
  /\ ((eta_pi / (INR B * sqrt (INR M))) * (INR B * sqrt (INR M)) = eta_pi)
  /\ ((eta_f / (INR B * sqrt (INR M))) * (INR B * sqrt (INR M)) = eta_f)
  /\ (sumN B (fun b => (eta_w / (INR B * sqrt (INR N))) * (feta b * rho b * Delta b * phi_b b jw)) =
      (eta_w / (INR B * sqrt (INR N))) * sumN B (fun b => feta b * rho b * Delta b * phi_b b jw))
  /\ (sumN B (fun b => (eta_pi / (INR B * sqrt (INR M))) * (fstar b * force_pi sig_pi (rho b) (Delta b) (Ract b) * psi_b b jpi)) =
      (eta_pi / (INR B * sqrt (INR M))) * sumN B (fun b => fstar b * force_pi sig_pi (rho b) (Delta b) (Ract b) * psi_b b jpi))
  /\ (eta_mu * (p4_pi p jmu - p4_mu p jmu) = eta_mu * p4_pi p jmu - eta_mu * p4_mu p jmu)
  /\ ((1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) * sqrt (INR M) = sqrt (INR M) + dot M (p4_aux p) (psi s))
  /\ (sumN B (fun b => (eta_f / (INR B * sqrt (INR M))) * ((i_next b + gamma * rho b * feta b - fnext b) * psi_b b jeta)) =
      (eta_f / (INR B * sqrt (INR M))) * sumN B (fun b => (i_next b + gamma * rho b * feta b - fnext b) * psi_b b jeta)).
Proof.
  intros N M B gamma eta_w eta_pi eta_f eta_mu sig_pi
         p phi psi phi_b psi_b rho Delta Ract fstar feta i_next fnext
         w_R s s_next jw jpi jmu jeta t1 t2 G HN HM HB.
  assert (HB_pos : 0 < INR B) by exact HB.
  assert (HN_sqrt_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HM_sqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  assert (HB_nz : INR B <> 0) by (apply Rgt_not_eq; exact HB_pos).
  assert (HN_sqrt_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HN_sqrt_pos).
  assert (HM_sqrt_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HM_sqrt_pos).
  assert (HBN_nz : INR B * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB_pos | exact HN_sqrt_pos]).
  assert (HBM_nz : INR B * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB_pos | exact HM_sqrt_pos]).
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - field; repeat match goal with |- _ /\ _ => split end; try exact HB_nz; try exact HN_sqrt_nz; try exact HBN_nz; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat match goal with |- _ /\ _ => split end; try exact HB_nz; try exact HM_sqrt_nz; try exact HBM_nz; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat match goal with |- _ /\ _ => split end; try exact HB_nz; try exact HM_sqrt_nz; try exact HBM_nz; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - apply sumN_scale_l.
  - apply sumN_scale_l.
  - ring.
  - field; repeat match goal with |- _ /\ _ => split end; try exact HM_sqrt_nz; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - apply sumN_scale_l.
Qed.
