From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0136_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (phi psi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (gamma sig_pi rho Delta R_act : R)
         (P : Param4) (eta_w eta_pi eta_eta eta_mu b_mu : R)
         (B : R) (n : nat)
         (i_val f_a f_a_next : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) )
 /\ ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) )
 /\ ( (1 - eta_mu) ^ n * b_mu + dot M (p4_mu P) (psi s) / sqrt (INR M)
      - dot M (p4_pi P) (psi s) / sqrt (INR M)
      = (1 - eta_mu) ^ n * b_mu
        + (dot M (p4_mu P) (psi s) - dot M (p4_pi P) (psi s)) / sqrt (INR M) )
 /\ ( eta_w * (rho * Delta * dot N (p4_w P) (phi s)) / (B * sqrt (INR N))
      + eta_pi * (force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s)) / (B * sqrt (INR M))
      + eta_eta * ((i_val + gamma * rho * f_a - f_a_next) * dot M (p4_aux P) (psi s_next)) / (B * sqrt (INR M))
      =
      (eta_w / (B * sqrt (INR N))) * (rho * Delta * dot N (p4_w P) (phi s))
      + (eta_pi / (B * sqrt (INR M))) * (force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s))
      + (eta_eta / (B * sqrt (INR M))) * ((i_val + gamma * rho * f_a - f_a_next) * dot M (p4_aux P) (psi s_next)) ).
Proof.
  intros Y1 Y2 t1 t2 G N M phi psi w w_R s s_next gamma sig_pi rho Delta R_act P eta_w eta_pi eta_eta eta_mu b_mu B n i_val f_a f_a_next HN HM HB.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - remember ((1 - eta_mu) ^ n * b_mu) as b0 eqn:Hb0.
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - remember (force_pi sig_pi rho Delta R_act) as fpi eqn:Hfpi.
    assert (HBnz : B <> 0) by (intro H; rewrite H in HB; lra).
    assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HBN : B * sqrt (INR N) <> 0).
    { intro Hzero. apply Rmult_integral in Hzero. destruct Hzero as [HBz | Hsz]; [exact (HBnz HBz) | exact (HsN Hsz)]. }
    assert (HBM : B * sqrt (INR M) <> 0).
    { intro Hzero. apply Rmult_integral in Hzero. destruct Hzero as [HBz | Hsz]; [exact (HBnz HBz) | exact (HsM Hsz)]. }
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
