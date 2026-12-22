From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0068_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (etaw etapi etamu k0 sigpi gamma rho Delta Ract eps : R)
         (phi : nat -> Vec)
         (w wR : Vec)
         (s s_next : nat)
         (t2 : nat -> nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < sigpi ->
    0 < rho ->
    rho <= 4 / 3 ->
    eps = 1 / 4 ->
    etamu = 0 ->
    dirac_eval s (fun y1 : nat => dirac_eval (t2 y1) (fun y2 : nat => G y1 y2)) = G s (t2 s) /\
    (proj_V N phi wR s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => wR j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (sqrt (INR Bbatch) * (etaw / (INR Bbatch * sqrt (INR N))) =
       etaw / (sqrt (INR Bbatch) * sqrt (INR N))) /\
    (sqrt (INR Bbatch) * (etapi / (INR Bbatch * sqrt (INR M))) =
       etapi / (sqrt (INR Bbatch) * sqrt (INR M))) /\
    (etamu / (INR Bbatch * sqrt (INR M)) = 0) /\
    (k0 * rho * Delta * Ract / (sigpi ^ 2) =
       k0 * force_pi sigpi rho Delta Ract) /\
    ((etapi / (INR Bbatch * sqrt (INR M))) *
       (INR Bbatch * (k0 * force_pi sigpi rho Delta Ract)) =
     (sqrt (INR Bbatch) * (etapi / (INR Bbatch * sqrt (INR M)))) *
       (sqrt (INR Bbatch) * (k0 * force_pi sigpi rho Delta Ract))) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    0 < rho /\
    rho <= 1 / (1 - eps).
Proof.
  intros N M Bbatch etaw etapi etamu k0 sigpi gamma rho Delta Ract eps
         phi w wR s s_next t2 G HN HM HB Hsig Hrho Hrho_le Heps Hetamu.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w wR s s_next HN).
  - set (sb := sqrt (INR Bbatch)).
    assert (Hsb_sq : sb * sb = INR Bbatch)
      by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb)
      by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsq_pos : 0 < sb * sb)
      by (apply Rmult_lt_0_compat; lra).
    assert (HsqrtN_pos : 0 < sqrt (INR N))
      by (apply sqrt_lt_R0; lra).
    assert (Hden1_pos : 0 < (sb * sb) * sqrt (INR N))
      by (apply Rmult_lt_0_compat; [exact Hsq_pos | exact HsqrtN_pos]).
    assert (Hden2_pos : 0 < sb * sqrt (INR N))
      by (apply Rmult_lt_0_compat; [exact Hsb_pos | exact HsqrtN_pos]).
    rewrite <- Hsb_sq.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - set (sb := sqrt (INR Bbatch)).
    assert (Hsb_sq : sb * sb = INR Bbatch)
      by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb)
      by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsq_pos : 0 < sb * sb)
      by (apply Rmult_lt_0_compat; lra).
    assert (HsqrtM_pos : 0 < sqrt (INR M))
      by (apply sqrt_lt_R0; lra).
    assert (Hden1_pos : 0 < (sb * sb) * sqrt (INR M))
      by (apply Rmult_lt_0_compat; [exact Hsq_pos | exact HsqrtM_pos]).
    assert (Hden2_pos : 0 < sb * sqrt (INR M))
      by (apply Rmult_lt_0_compat; [exact Hsb_pos | exact HsqrtM_pos]).
    rewrite <- Hsb_sq.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite Hetamu.
    assert (HsqrtM_pos : 0 < sqrt (INR M))
      by (apply sqrt_lt_R0; lra).
    assert (Hprod_pos : 0 < INR Bbatch * sqrt (INR M))
      by (apply Rmult_lt_0_compat; [lra | exact HsqrtM_pos]).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold force_pi.
    field; repeat split; try lra; try nra.
  - set (sb := sqrt (INR Bbatch)).
    set (cpi := etapi / (INR Bbatch * sqrt (INR M))).
    set (fpi := k0 * force_pi sigpi rho Delta Ract).
    assert (Hsb_sq : sb * sb = INR Bbatch)
      by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb_sq.
    ring.
  - field; repeat split; try lra; try nra.
  - exact Hrho.
  - rewrite Heps.
    assert (Heq : 1 / (1 - (1 / 4)) = 4 / 3)
      by (field; repeat split; lra).
    rewrite Heq.
    exact Hrho_le.
Qed.
