From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0206_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (P : Param4)
         (w_R : Vec) (phi psi : nat -> Vec)
         (gamma eta_w eta_pi eta_f B_r : R)
         (kzero rho Delta R_act f_eta sig_pi i_next f_next : R)
         (s s_next s_b : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval s
       (fun y1 : nat =>
          dirac_eval s_next
            (fun y2 : nat =>
               kzero * rho * Delta * f_eta * proj_V N phi w_R y1 +
               kzero * rho * Delta * f_eta * gamma * proj_V N phi (p4_w P) y2 -
               kzero * rho * Delta * f_eta * proj_V N phi (p4_w P) y1)) =
     kzero * rho * Delta * f_eta * proj_V N phi w_R s +
     kzero * rho * Delta * f_eta * gamma * proj_V N phi (p4_w P) s_next -
     kzero * rho * Delta * f_eta * proj_V N phi (p4_w P) s) /\
    (proj_V N phi w_R s +
     gamma * proj_V N phi (p4_w P) s_next -
     proj_V N phi (p4_w P) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - p4_w P j) (phi s) +
        gamma * dot N (p4_w P) (phi s_next))) /\
    ((eta_w / (B_r * sqrt (INR N))) *
       (B_r * (kzero * rho * Delta * dot N (phi s_b) (phi s_b))) =
     eta_w * kzero * rho * Delta * dot N (phi s_b) (phi s_b) /
     sqrt (INR N)) /\
    ((eta_pi / (B_r * sqrt (INR M))) *
       (B_r * (f_eta * force_pi sig_pi rho Delta R_act *
               dot M (psi s_b) (psi s_b))) =
     eta_pi * f_eta * force_pi sig_pi rho Delta R_act *
       dot M (psi s_b) (psi s_b) / sqrt (INR M)) /\
    ((eta_f / (B_r * sqrt (INR M))) *
       (B_r * ((i_next + gamma * rho * f_eta - f_next) *
               dot M (psi s_next) (psi s_next))) =
     eta_f * (i_next + gamma * rho * f_eta - f_next) *
       dot M (psi s_next) (psi s_next) / sqrt (INR M)).
Proof.
  intros N M P w_R phi psi gamma eta_w eta_pi eta_f B_r
         kzero rho Delta R_act f_eta sig_pi i_next f_next s s_next s_b
         HN HM HB Hsig.
  assert (HBnz : B_r <> 0) by lra.
  assert (Hsig2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  assert (HsN : sqrt (INR N) <> 0) by
    (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HsM : sqrt (INR M) <> 0) by
    (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination s (fun _ : nat => s_next)
             (fun (y1 y2 : nat) =>
                kzero * rho * Delta * f_eta * proj_V N phi w_R y1 +
                kzero * rho * Delta * f_eta * gamma * proj_V N phi (p4_w P) y2 -
                kzero * rho * Delta * f_eta * proj_V N phi (p4_w P) y1)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w P) w_R s s_next HN).
  - field; repeat match goal with |- _ /\ _ => split end; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - field; repeat match goal with |- _ /\ _ => split end; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - field; repeat match goal with |- _ /\ _ => split end; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
