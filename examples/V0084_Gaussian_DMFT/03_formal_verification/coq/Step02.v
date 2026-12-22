From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0084_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (N M : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi B_r sig_pi rho Delta R_act phi_val : R)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (B_r * sqrt (INR N))) * (rho * Delta * phi_val) =
       eta_w * (rho * Delta * phi_val) / (B_r * sqrt (INR N))) /\
    ((eta_pi / (B_r * sqrt (INR M))) * force_pi sig_pi rho Delta R_act =
       eta_pi * rho * Delta * R_act / (B_r * sqrt (INR M) * sig_pi ^ 2)) /\
    (sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act).
Proof.
  intros Y1 Y2 N M gamma phi w w_R s s_next eta_w eta_pi B_r sig_pi rho Delta R_act phi_val t1 t2 G HN HM HB Hsig.
  assert (HBnz : B_r <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
  assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
  assert (HBNnz : B_r * sqrt (INR N) <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]).
  assert (HBMnz : B_r * sqrt (INR M) <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]).
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  assert (HBM2nz : (B_r * sqrt (INR M)) * sig_pi ^ 2 <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat;
     [ apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]
     | nra ]).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; try exact HBnz; try exact HNnz; try exact HBNnz; try exact Hsig2; try lra; try nra.
  - unfold force_pi; field; try exact HBnz; try exact HMnz; try exact HBMnz; try exact Hsig2; try exact HBM2nz; try lra; try nra.
  - unfold force_pi; field; try exact Hsig2; try lra; try nra.
Qed.
