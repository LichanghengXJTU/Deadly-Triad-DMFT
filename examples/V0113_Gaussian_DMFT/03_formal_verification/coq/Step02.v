From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0113_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma etaw etapi B sigpi k0 rho Delta_val R_act : R)
         (phi psi : nat -> Vec) (w_R : Vec) (s s_next : nat) (P : Param3),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sigpi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi (p_w P) s_next - proj_V N phi (p_w P) s =
        / sqrt (INR N) * (dot N (fun j => w_R j - p_w P j) (phi s) +
                          gamma * dot N (p_w P) (phi s_next)))
    /\ ((etaw / (B * sqrt (INR N))) * (k0 * rho * Delta_val * proj_V N phi (p_w P) s) =
        etaw * k0 * rho * Delta_val * proj_V N phi (p_w P) s / (B * sqrt (INR N)))
    /\ ((etapi / (B * sqrt (INR M))) *
          (force_pi sigpi rho Delta_val R_act * proj_V M psi (p_pi P) s) =
        etapi * (rho * Delta_val * R_act / sigpi ^ 2) * proj_V M psi (p_pi P) s
          / (B * sqrt (INR M)))
    /\ (dot M (fun j => p_mu P j - p_mu P j) (psi s) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma etaw etapi B sigpi k0 rho Delta_val R_act phi psi w_R s s_next P HN HM HB Hsig.
  assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  assert (HB0 : B <> 0) by lra.
  assert (Hsig0 : sigpi <> 0) by lra.
  assert (HIN : INR N <> 0) by lra.
  assert (HIM : INR M <> 0) by lra.
  assert (HsN0 : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsN_pos).
  assert (HsM0 : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsM_pos).
  assert (HBN0 : B * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsN_pos]).
  assert (HBM0 : B * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsM_pos]).
  assert (Hsig2 : sigpi ^ 2 <> 0) by (apply pow_nonzero; exact Hsig0).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply pow_nonzero; assumption).
  - unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply pow_nonzero; assumption).
  - unfold dot.
    transitivity (sumN M (fun _ : nat => 0)).
    + apply sumN_ext; intros j Hj; ring.
    + apply sumN_zero.
Qed.
