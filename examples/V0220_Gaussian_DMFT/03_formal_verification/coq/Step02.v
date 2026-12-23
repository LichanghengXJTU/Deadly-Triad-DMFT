From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0220_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (gamma eta_w eta_pi B sigma_pi rho Delta R_act kc psi_pi : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    sigma_pi <> 0 ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
      /\ proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
           / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
      /\ eta_w / (B * sqrt (INR N)) * (B * sqrt (INR N)) = eta_w
      /\ eta_pi / (B * sqrt (INR M)) * (B * sqrt (INR M)) = eta_pi
      /\ sqrt B * (eta_w / (B * sqrt (INR N))) = eta_w / (sqrt B * sqrt (INR N))
      /\ force_pi sigma_pi rho Delta R_act * psi_pi =
           rho * Delta * R_act * (1 / sigma_pi) * (psi_pi / sigma_pi)
      /\ kc * rho * Delta * proj_V N phi w s = rho * Delta * (kc * proj_V N phi w s) ).
Proof.
  intros Y1 Y2 t1 t2 G N M phi w w_R s s_next
         gamma eta_w eta_pi B sigma_pi rho Delta R_act kc psi_pi
         HN HM HB Hsig.
  remember (sqrt B) as sb eqn:HsB.
  assert (Hsb_pos : 0 < sb).
  { rewrite HsB. apply sqrt_lt_R0. exact HB. }
  assert (Hsb_sq : sb * sb = B).
  { rewrite HsB. apply sqrt_sqrt. lra. }
  assert (Hsb_nz : sb <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
  assert (HsN : sqrt (INR N) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
  assert (HsM : sqrt (INR M) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
  assert (HBN : B * sqrt (INR N) <> 0).
  { apply Rgt_not_eq.
    apply Rmult_gt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]. }
  assert (HBM : B * sqrt (INR M) <> 0).
  { apply Rgt_not_eq.
    apply Rmult_gt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]. }
  assert (HsbN : sb * sqrt (INR N) <> 0).
  { apply Rgt_not_eq.
    apply Rmult_gt_0_compat; [exact Hsb_pos | apply sqrt_lt_R0; exact HN]. }
  assert (Hsb_sbN : sb * sb * sqrt (INR N) <> 0).
  { apply Rgt_not_eq.
    apply Rmult_gt_0_compat.
    - apply Rmult_gt_0_compat; [exact Hsb_pos | exact Hsb_pos].
    - apply sqrt_lt_R0; exact HN. }
  assert (Hsigma2 : sigma_pi ^ 2 <> 0).
  { intro Hsq. apply Hsig. nra. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
  - rewrite <- Hsb_sq.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold force_pi.
    field; repeat split; try assumption; try lra; try nra.
  - ring.
Qed.
