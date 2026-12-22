From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0056_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma B sig_pi eta_w eta_pi eta_f kc ka rho Delta R_act
          psi_scalar F_eta psi_p_scalar : R)
         (phi : nat -> Vec) (p : Param4) (w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next -
       proj_V N phi (p4_w p) s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - p4_w p j) (phi s) +
          gamma * dot N (p4_w p) (phi s_next))) /\
    ((eta_w / (B * sqrt (INR N))) *
       (kc * rho * Delta * psi_scalar) +
     (eta_pi / (B * sqrt (INR M))) *
       (ka * rho * Delta * R_act / (sig_pi ^ 2) * psi_scalar) +
     (eta_f / (B * sqrt (INR M))) *
       (F_eta * psi_p_scalar) =
     eta_w * kc * rho * Delta * psi_scalar /
       (B * sqrt (INR N)) +
     eta_pi * ka * rho * Delta * R_act * psi_scalar /
       (B * sqrt (INR M) * (sig_pi ^ 2)) +
     eta_f * F_eta * psi_p_scalar /
       (B * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma B sig_pi eta_w eta_pi eta_f kc ka rho
         Delta R_act psi_scalar F_eta psi_p_scalar phi p w_R s s_next
         HN HM HB Hsigpi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - apply (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - assert (H_B_neq : B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (H_sqrtN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (H_sqrtM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (H_BsqrtN_pos : 0 < B * sqrt (INR N)) by
      (apply Rmult_lt_0_compat; [lra | exact H_sqrtN_pos]).
    assert (H_BsqrtM_pos : 0 < B * sqrt (INR M)) by
      (apply Rmult_lt_0_compat; [lra | exact H_sqrtM_pos]).
    assert (H_sigpi2_pos : 0 < sig_pi ^ 2) by
      (replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring; nra).
    assert (H_BsqrtM_sig_pos :
      0 < B * sqrt (INR M) * (sig_pi ^ 2)) by
      (apply Rmult_lt_0_compat;
       [exact H_BsqrtM_pos | exact H_sigpi2_pos]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; assumption).
Qed.
