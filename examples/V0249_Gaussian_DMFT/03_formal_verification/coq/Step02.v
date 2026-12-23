From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0249_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat)
         (sig_pi i_state rho_r Delta_r R_act gamma eta_w eta_pi eta_f kc : R)
         (phi psi : nat -> Vec) (w w_R eta_vec : Vec)
         (s s_next : nat) (sw spi seta : nat -> nat)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR Bbatch)
         (Hsig : sig_pi <> 0),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  (sumN Bbatch (fun b => (eta_w / (INR Bbatch * sqrt (INR N))) *
       (kc * rho_r * Delta_r * proj_V N phi w (sw b)))
    = (eta_w * sumN Bbatch (fun b => kc * rho_r * Delta_r * proj_V N phi w (sw b))) /
      (INR Bbatch * sqrt (INR N))) /\
  (sumN Bbatch (fun b => (eta_pi / (INR Bbatch * sqrt (INR M))) *
       (force_pi sig_pi rho_r Delta_r R_act * dot M eta_vec (psi (spi b))))
    = (eta_pi * sumN Bbatch (fun b => force_pi sig_pi rho_r Delta_r R_act * dot M eta_vec (psi (spi b)))) /
      (INR Bbatch * sqrt (INR M))) /\
  (sumN Bbatch (fun b => (eta_f / (INR Bbatch * sqrt (INR M))) *
       ((i_state + gamma * rho_r * dot M eta_vec (psi (sw b)) - dot M eta_vec (psi (spi b))) * dot M eta_vec (psi (seta b))))
    = (eta_f * sumN Bbatch (fun b => (i_state + gamma * rho_r * dot M eta_vec (psi (sw b)) - dot M eta_vec (psi (spi b))) * dot M eta_vec (psi (seta b)))) /
      (INR Bbatch * sqrt (INR M))).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact HN.
  - rewrite sumN_scale_l.
    assert (HNden : INR Bbatch * sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HN]).
    field; repeat split;
      try exact HNden; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - rewrite sumN_scale_l.
    assert (HMden : INR Bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HM]).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro Hzero; apply Hsig; nra).
    field; repeat split;
      try exact HMden; try exact Hsig; try exact Hsig2;
      try assumption; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - rewrite sumN_scale_l.
    assert (HMden : INR Bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HM]).
    field; repeat split;
      try exact HMden; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
