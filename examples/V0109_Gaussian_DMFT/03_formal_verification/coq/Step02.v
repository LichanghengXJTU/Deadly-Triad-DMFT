From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0109_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi Bbat sig_pi rho Delta R_act k0 phi_b psi_b : R)
         (w w_R : Vec) (phi : nat -> Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bbat ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
    ((eta_w / (Bbat * sqrt (INR N))) * (Bbat * (rho * Delta * phi_b)) =
      (sqrt Bbat * (eta_w / (Bbat * sqrt (INR N)))) *
        ((Bbat * (rho * Delta * phi_b)) / sqrt Bbat)) /\
    ((eta_pi / (Bbat * sqrt (INR M))) *
        (Bbat * (k0 * force_pi sig_pi rho Delta R_act * psi_b)) =
      (sqrt Bbat * (eta_pi / (Bbat * sqrt (INR M)))) *
        ((Bbat * (k0 * force_pi sig_pi rho Delta R_act * psi_b)) /
         sqrt Bbat)) /\
    ((sqrt Bbat * (eta_pi / (Bbat * sqrt (INR M)))) *
        ((Bbat * (k0 * force_pi sig_pi rho Delta R_act * psi_b)) /
         sqrt Bbat) =
      (eta_pi / (Bbat * sqrt (INR M))) * Bbat *
        (k0 * rho * Delta * R_act * (1 / (sig_pi ^ 2)) * psi_b)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi Bbat sig_pi rho Delta R_act k0 phi_b psi_b w w_R phi s s_next HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact HN.
  - field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
  - unfold force_pi.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
  - unfold force_pi.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
Qed.
