From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0080_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma eta_w eta_pi eta_f k0 sig_pi rho Delta a b_mu : R)
         (phi psi : nat -> Vec) (w_R : Vec) (s s_next : nat)
         (p : Param4) (Fw Fpi Feta : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next - proj_V N phi (p4_w p) s =
      / sqrt (INR N) * (dot N (fun j => w_R j - (p4_w p) j) (phi s) +
                          gamma * dot N (p4_w p) (phi s_next))) /\
    (((b_mu + dot M (p4_mu p) (psi s) / sqrt (INR M)) -
        dot M (p4_pi p) (psi s) / sqrt (INR M)) =
      b_mu + (dot M (p4_mu p) (psi s) - dot M (p4_pi p) (psi s)) / sqrt (INR M)) /\
    (((1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) * k0) =
      k0 + (dot M (p4_aux p) (psi s) / sqrt (INR M)) * k0) /\
    (k0 * force_pi sig_pi rho Delta (a - dot M (p4_pi p) (psi s) / sqrt (INR M)) =
      k0 * (rho * Delta * (a - dot M (p4_pi p) (psi s) / sqrt (INR M))) / sig_pi ^ 2) /\
    ((eta_w / (INR B * sqrt (INR N))) * sumN B Fw =
      (sqrt (INR B) * (eta_w / (INR B * sqrt (INR N)))) * sumN B Fw / sqrt (INR B)) /\
    ((eta_pi / (INR B * sqrt (INR M))) * sumN B Fpi =
      (sqrt (INR B) * (eta_pi / (INR B * sqrt (INR M)))) * sumN B Fpi / sqrt (INR B)) /\
    ((eta_f / (INR B * sqrt (INR M))) * sumN B Feta =
      (sqrt (INR B) * (eta_f / (INR B * sqrt (INR M)))) * sumN B Feta / sqrt (INR B)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma eta_w eta_pi eta_f k0 sig_pi rho Delta a b_mu
         phi psi w_R s s_next p Fw Fpi Feta HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - set (x := dot M (p4_aux p) (psi s) / sqrt (INR M)).
    ring.
  - unfold force_pi.
    set (rval := a - dot M (p4_pi p) (psi s) / sqrt (INR M)).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - set (cw := eta_w / (INR B * sqrt (INR N))).
    set (accw := sumN B Fw).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - set (cpi := eta_pi / (INR B * sqrt (INR M))).
    set (accpi := sumN B Fpi).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - set (ceta := eta_f / (INR B * sqrt (INR M))).
    set (acceta := sumN B Feta).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
