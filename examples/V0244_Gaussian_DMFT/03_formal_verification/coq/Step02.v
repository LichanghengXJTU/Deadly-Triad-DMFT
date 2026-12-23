From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0244_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma eta_w eta_pi eta_f sig_pi rho Delta R_act f_eta isrc f_etan : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (INR B * sqrt (INR N))) * (rho * Delta * proj_V N phi w_R s) =
      (eta_w / INR B) * (rho * Delta * proj_V N phi w_R s) / sqrt (INR N)) /\
    (force_pi sig_pi rho Delta R_act * f_eta =
      rho * Delta * R_act * f_eta / (sig_pi ^ 2)) /\
    ((eta_pi / (INR B * sqrt (INR M))) * (force_pi sig_pi rho Delta R_act * f_eta) =
      (eta_pi / INR B) * (rho * Delta * R_act * f_eta) / (sig_pi ^ 2 * sqrt (INR M))) /\
    ((eta_f / (INR B * sqrt (INR M))) * (isrc + gamma * rho * f_eta - f_etan) =
      (eta_f / INR B) * (isrc + gamma * rho * f_eta - f_etan) / sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma eta_w eta_pi eta_f sig_pi rho Delta R_act f_eta isrc f_etan phi w w_R s s_next HN HM HB Hsig.
  assert (HBN : INR B <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
  assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
  assert (Hsig_pi : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (Hsig2pos : 0 < sig_pi ^ 2) by nra.
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2pos).
  assert (HBNprod_pos : 0 < INR B * sqrt (INR N)) by (apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]).
  assert (HBNprod : INR B * sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HBNprod_pos).
  assert (HBMprod_pos : 0 < INR B * sqrt (INR M)) by (apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]).
  assert (HBMprod : INR B * sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HBMprod_pos).
  assert (HsigM_pos : 0 < sig_pi ^ 2 * sqrt (INR M)) by (apply Rmult_lt_0_compat; [exact Hsig2pos | apply sqrt_lt_R0; exact HM]).
  assert (HsigM : sig_pi ^ 2 * sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsigM_pos).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - unfold force_pi; field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - unfold force_pi; field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
