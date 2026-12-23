From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0198_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (HN : 0 < INR N) (HM : 0 < INR M)
         (B eta_w eta_pi eta_f sig_pi_sq rho delta_val R_act feta fetap ins : R)
         (p : Param4) (feat_w feat_pi feat_eta : Vec)
         (HB : 0 < B) (Hsig_sq : sig_pi_sq <> 0),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
   G t1 (t2 t1))
  /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
   / sqrt (INR N) *
     (dot N (fun j => w_R j - w j) (phi s) +
      gamma * dot N w (phi s_next)))
  /\
  ((eta_w / (B * sqrt (INR N))) *
       (feta * rho * delta_val) * dot N (p4_w p) feat_w
   + (eta_pi / (B * sqrt (INR M))) *
       (feta * rho * delta_val * (R_act / sig_pi_sq)) *
       dot M (p4_pi p) feat_pi
   + (eta_f / (B * sqrt (INR M))) *
       (ins + gamma * rho * feta - fetap) *
       dot M (p4_aux p) feat_eta
   =
   (eta_w * feta * rho * delta_val * dot N (p4_w p) feat_w) /
     (B * sqrt (INR N))
   + (eta_pi * feta * rho * delta_val * (R_act / sig_pi_sq) *
        dot M (p4_pi p) feat_pi) / (B * sqrt (INR M))
   + (eta_f * (ins + gamma * rho * feta - fetap) *
        dot M (p4_aux p) feat_eta) / (B * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next HN HM
         B eta_w eta_pi eta_f sig_pi_sq rho delta_val R_act feta fetap ins
         p feat_w feat_pi feat_eta HB Hsig_sq.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBs : B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HNs : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HMs : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HBNs : B * sqrt (INR N) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H | H];
        [exact (HBs H) | exact (HNs H)]. }
    assert (HBMs : B * sqrt (INR M) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H | H];
        [exact (HBs H) | exact (HMs H)]. }
    field; repeat split; try lra; try nra; try assumption.
Qed.
