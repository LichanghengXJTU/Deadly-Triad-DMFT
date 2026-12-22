From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0067_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi eta_mu sig_pi rho Delta R_act phi_s psi_s
          k_c k_a k_w c_w c_pi c_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    eta_mu = 0 ->
    c_w = eta_w / (INR B * sqrt (INR N)) ->
    c_pi = eta_pi / (INR B * sqrt (INR M)) ->
    c_mu = eta_mu / (INR B * sqrt (INR M)) ->
    k_c = 1%R ->
    k_a = 1%R ->
    k_w = sqrt (INR B) * c_w ->
    (dirac_eval 0%nat (fun n : nat => dirac_eval (S n) (fun m : nat => G n m)) = G 0%nat 1%nat) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (c_mu = 0) /\
    (k_c * c_w * rho * Delta * phi_s =
       k_c * eta_w * rho * Delta * phi_s / (INR B * sqrt (INR N))) /\
    (k_a * c_pi * force_pi sig_pi rho 1%R R_act * psi_s =
       k_a * eta_pi * rho * R_act * psi_s /
         (INR B * sqrt (INR M) * sig_pi ^ 2)) /\
    (k_c * ((k_w / sqrt (INR B)) * rho * Delta * phi_s) =
       k_c * eta_w * rho * Delta * phi_s / (INR B * sqrt (INR N))).
Proof.
  intros N M B gamma eta_w eta_pi eta_mu sig_pi rho Delta R_act phi_s psi_s
         k_c k_a k_w c_w c_pi c_mu phi w w_R s s_next G
         HN HM HB Hsig Hetamu Hcw Hcpi Hcmu Hkc Hka Hkw.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat 0%nat S G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hcmu, Hetamu.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
  - rewrite Hcw.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
  - rewrite Hcpi.
    unfold force_pi.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
  - rewrite Hkw, Hcw.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try lra; try nra; try (apply sqrt_lt_R0; lra)).
Qed.
