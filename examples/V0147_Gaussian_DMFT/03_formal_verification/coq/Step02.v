From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0147_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma etaw etapi etaf kc ka rho Delta Ract sig_pi iu fetap : R)
         (phi psi : nat -> Vec)
         (w w_R : Vec)
         (s s_next : nat)
         (p : Param4),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((etaw / (INR B * sqrt (INR N))) *
       (kc * rho * Delta * dot N (p4_w p) (phi s)) =
       etaw * kc * rho * Delta * dot N (p4_w p) (phi s) /
       (INR B * sqrt (INR N))) /\
    ((etapi / (INR B * sqrt (INR M))) *
       (ka * force_pi sig_pi rho Delta Ract * dot M (p4_pi p) (psi s)) =
       etapi * ka * force_pi sig_pi rho Delta Ract * dot M (p4_pi p) (psi s) /
       (INR B * sqrt (INR M))) /\
    ((etaf / (INR B * sqrt (INR M))) *
       ((iu + gamma * rho * kc - fetap) * dot M (p4_aux p) (psi s_next)) =
       etaf * (iu + gamma * rho * kc - fetap) * dot M (p4_aux p) (psi s_next) /
       (INR B * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma etaw etapi etaf kc ka rho Delta Ract sig_pi iu fetap
         phi psi w w_R s s_next p HN HM HB.
  repeat match goal with
         |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; exact HB);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; lra]).
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; exact HB);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; lra]).
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; exact HB);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; lra]).
Qed.
