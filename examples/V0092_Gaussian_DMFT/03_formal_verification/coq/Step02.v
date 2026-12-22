From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0092_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma eta_w eta_pi eta_f kc ka rho Delta R_act sig_pi i_s : R)
         (phi : nat -> Vec) (psi_s psi_p phi_s : Vec)
         (w w_R : Vec) (s s_next : nat) (Phi : Param4),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval t1
       (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    ((eta_w / (INR B * sqrt (INR N))) * INR B
       = eta_w / sqrt (INR N)) /\
    ((eta_pi / (INR B * sqrt (INR M))) * INR B
       = eta_pi / sqrt (INR M)) /\
    ((eta_f / (INR B * sqrt (INR M))) * INR B
       = eta_f / sqrt (INR M)) /\
    ((eta_w / (INR B * sqrt (INR N))) *
       (INR B * (kc * rho * Delta * dot N (p4_w Phi) phi_s))
       = (eta_w / sqrt (INR N)) *
         (kc * rho * Delta * dot N (p4_w Phi) phi_s)) /\
    ((eta_pi / (INR B * sqrt (INR M))) *
       (INR B * (ka * force_pi sig_pi rho Delta R_act *
                   dot M (p4_pi Phi) psi_s))
       = (eta_pi / sqrt (INR M)) *
         (ka * force_pi sig_pi rho Delta R_act *
            dot M (p4_pi Phi) psi_s)) /\
    ((eta_f / (INR B * sqrt (INR M))) *
       (INR B *
        dot M (p4_aux Phi)
          (fun j : nat =>
             (i_s + gamma * rho *
                (1 + dot M (p4_aux Phi) psi_s / sqrt (INR M))
              - (1 + dot M (p4_aux Phi) psi_p / sqrt (INR M))) * psi_p j))
       = (eta_f / sqrt (INR M)) *
         dot M (p4_aux Phi)
           (fun j : nat =>
              (i_s + gamma * rho *
                 (1 + dot M (p4_aux Phi) psi_s / sqrt (INR M))
               - (1 + dot M (p4_aux Phi) psi_p / sqrt (INR M))) * psi_p j)) /\
    (dot N (p4_mu Phi) (fun _ : nat => 0) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma eta_w eta_pi eta_f kc ka rho Delta
         R_act sig_pi i_s phi psi_s psi_p phi_s w w_R s s_next Phi
         HN HM HB Hsig.
  assert (HNz : sqrt (INR N) <> 0) by
    (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HMz : sqrt (INR M) <> 0) by
    (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HBz : INR B <> 0) by lra.
  assert (Hsigz : sig_pi <> 0) by lra.
  assert (Hsig2z : sig_pi ^ 2 <> 0) by
    (apply Rgt_not_eq; nra).
  assert (HBNz : INR B * sqrt (INR N) <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat;
     [exact HB | apply sqrt_lt_R0; exact HN]).
  assert (HBMz : INR B * sqrt (INR M) <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat;
     [exact HB | apply sqrt_lt_R0; exact HM]).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - set (F_w := kc * rho * Delta * dot N (p4_w Phi) phi_s).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - set (F_pi := ka * force_pi sig_pi rho Delta R_act *
                  dot M (p4_pi Phi) psi_s).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - set (F_eta := dot M (p4_aux Phi)
          (fun j : nat =>
             (i_s + gamma * rho *
                (1 + dot M (p4_aux Phi) psi_s / sqrt (INR M))
              - (1 + dot M (p4_aux Phi) psi_p / sqrt (INR M))) * psi_p j)).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold dot.
    assert (Hmu :
      sumN N (fun i : nat => p4_mu Phi i * 0) =
      sumN N (fun _ : nat => 0)) by
      (apply sumN_ext; intros i Hi; ring).
    rewrite Hmu.
    apply sumN_zero.
Qed.
