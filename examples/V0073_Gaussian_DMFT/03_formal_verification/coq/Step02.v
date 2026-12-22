From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0073_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (B gamma k0 rho_w Delta_w eta_w eta_pi fstar sig_pi rho_pi Delta_pi R_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (psi : nat -> Vec) (theta_pi : Vec) (s_pi : nat),
    0 < B ->
    0 < INR N ->
    0 < INR M ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (B * sqrt (INR N))) * (k0 * rho_w * Delta_w * proj_V N phi w s) +
     (eta_pi / (B * sqrt (INR M))) * (fstar * (force_pi sig_pi rho_pi Delta_pi R_pi * proj_V M psi theta_pi s_pi))
     =
     (eta_w / B) * (k0 * rho_w * Delta_w * proj_V N phi w s / sqrt (INR N)) +
     (eta_pi / B) * (fstar * (force_pi sig_pi rho_pi Delta_pi R_pi * proj_V M psi theta_pi s_pi) / sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma k0 rho_w Delta_w eta_w eta_pi fstar sig_pi rho_pi Delta_pi R_pi phi w w_R s s_next psi theta_pi s_pi HB HN HM Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - assert (HBnz : B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsqrtN : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
    assert (HsqrtM : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
    assert (HBN : B * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]).
    assert (HBM : B * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]).
    assert (Hsig2 : sig_pi ^ 2 <> 0)
      by (apply Rgt_not_eq; nra).
    field; repeat split; try assumption;
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
           try exact HB; try (apply sqrt_lt_R0; lra); try nra).
Qed.
