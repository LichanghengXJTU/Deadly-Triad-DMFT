From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0251_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (gamma eta_w eta_pi sig_pi rho Delta R_act B_r F_w F_pi : R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
     /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                         gamma * dot N w (phi s_next)))
     /\ (force_pi sig_pi rho Delta R_act = rho * Delta * (R_act / (sig_pi ^ 2)))
     /\ ((eta_w / sqrt (INR N)) * F_w =
        B_r * (eta_w / (B_r * sqrt (INR N))) * F_w)
     /\ ((eta_pi / sqrt (INR M)) * F_pi =
        B_r * (eta_pi / (B_r * sqrt (INR M))) * F_pi)).
Proof.
  intros Y1 Y2 t1 t2 G N M phi w w_R s s_next gamma eta_w eta_pi sig_pi rho Delta R_act B_r F_w F_pi HsN HsM HsB.
  assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HsN).
  assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HsM).
  assert (HB_nz : B_r <> 0) by (apply Rgt_not_eq; exact HsB).
  assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsN_pos).
  assert (HsM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsM_pos).
  assert (HBsN_nz : B_r * sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HsB | exact HsN_pos]).
  assert (HBsM_nz : B_r * sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HsB | exact HsM_pos]).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HsN).
  - unfold force_pi, Rdiv; apply Rmult_assoc.
  - field; repeat split; assumption.
  - field; repeat split; assumption.
Qed.
