From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0012_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
          (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next)))
  /\
  (forall (N M B : nat) (p : Param4) (phi_s psi_s psi_sp : Vec)
          (eta_w eta_pi eta_f k_c k_a rho Delta R_act sig_pi gamma
           i_S f_eta f_eta_p : R),
      0 < INR N -> 0 < INR M -> 0 < INR B -> 0 < sig_pi ->
      sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))) *
        (k_c * rho * Delta * dot N (p4_w p) phi_s)
      + (eta_pi / (INR B * sqrt (INR M))) *
        (k_a * force_pi sig_pi rho Delta R_act * dot M (p4_pi p) psi_s)
      + (eta_f / (INR B * sqrt (INR M))) *
        ((i_S + gamma * rho * f_eta - f_eta_p) *
         dot M (p4_aux p) psi_sp)
      =
      eta_w * k_c * rho * Delta * dot N (p4_w p) phi_s
        / (sqrt (INR B) * sqrt (INR N))
      + eta_pi * k_a * force_pi sig_pi rho Delta R_act *
          dot M (p4_pi p) psi_s / (INR B * sqrt (INR M))
      + eta_f * (i_S + gamma * rho * f_eta - f_eta_p) *
          dot M (p4_aux p) psi_sp / (INR B * sqrt (INR M))).
Proof.
  split; [ | split ].
  - intros Y1 Y2 t1 t2 G.
    exact (eq06_dirac_embedding_elimination t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros N M B p phi_s psi_s psi_sp
      eta_w eta_pi eta_f k_c k_a rho Delta R_act sig_pi gamma
      i_S f_eta f_eta_p HN HM HB Hsigpi.
    remember (sqrt (INR B)) as sb eqn:Hsb.
    remember (sqrt (INR N)) as sn eqn:Hsn.
    remember (sqrt (INR M)) as sm eqn:Hsm.
    assert (Hsbpos : 0 < sb) by (rewrite Hsb; apply sqrt_lt_R0; lra).
    assert (Hsnpos : 0 < sn) by (rewrite Hsn; apply sqrt_lt_R0; lra).
    assert (Hsmpos : 0 < sm) by (rewrite Hsm; apply sqrt_lt_R0; lra).
    assert (Hsbnz : sb <> 0) by (apply Rgt_not_eq; exact Hsbpos).
    assert (Hsnnz : sn <> 0) by (apply Rgt_not_eq; exact Hsnpos).
    assert (Hsmnz : sm <> 0) by (apply Rgt_not_eq; exact Hsmpos).
    assert (Hsig_nz : sig_pi <> 0) by lra.
    assert (HBsq : INR B = sb * sb) by
      (rewrite Hsb; symmetry; apply sqrt_sqrt; lra).
    rewrite HBsq.
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
