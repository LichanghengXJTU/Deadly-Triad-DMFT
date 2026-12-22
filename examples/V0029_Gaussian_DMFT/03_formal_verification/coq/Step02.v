From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0029_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (Gf : Y1 -> Y2 -> R)
         (N M : nat) (HN : 0 < INR N) (HM : 0 < INR M)
         (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (sig_pi rho Delta tau sig_mu xi fstar psi : R)
         (Hsig : sig_pi <> 0)
         (eta_w eta_pi Bbatch : R) (HB : 0 < Bbatch),
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => Gf y1 y2)) = Gf t1 (t2 t1)
    /\ proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
         / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
    /\ fstar * psi * force_pi sig_pi rho Delta (tau + sig_mu * xi) =
         fstar * rho * Delta * (tau + sig_mu * xi) * psi / (sig_pi ^ 2)
    /\ sqrt Bbatch * (eta_w / (Bbatch * sqrt (INR N))) =
         eta_w / (sqrt Bbatch * sqrt (INR N))
    /\ sqrt Bbatch * (eta_pi / (Bbatch * sqrt (INR M))) =
         eta_pi / (sqrt Bbatch * sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 Gf N M HN HM gamma phi w w_R s s_next
         sig_pi rho Delta tau sig_mu xi fstar psi Hsig eta_w eta_pi Bbatch HB.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 Gf).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (intro H; nra).
  - set (sb := sqrt Bbatch).
    assert (Hsb_sq : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; exact HB).
    assert (Hsb_neq : sb <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
    assert (Hsb2_neq : sb * sb <> 0) by
      (apply Rmult_integral_contrapositive; split; exact Hsb_neq).
    assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HsN_neq : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsN_pos).
    assert (Hden1 : (sb * sb) * sqrt (INR N) <> 0) by
      (apply Rmult_integral_contrapositive; split; [exact Hsb2_neq | exact HsN_neq]).
    assert (Hden2 : sb * sqrt (INR N) <> 0) by
      (apply Rmult_integral_contrapositive; split; [exact Hsb_neq | exact HsN_neq]).
    rewrite <- Hsb_sq.
    field; repeat split; try assumption; try lra; try nra.
  - set (sb := sqrt Bbatch).
    assert (Hsb_sq : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; exact HB).
    assert (Hsb_neq : sb <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
    assert (Hsb2_neq : sb * sb <> 0) by
      (apply Rmult_integral_contrapositive; split; exact Hsb_neq).
    assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsM_neq : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsM_pos).
    assert (Hden1 : (sb * sb) * sqrt (INR M) <> 0) by
      (apply Rmult_integral_contrapositive; split; [exact Hsb2_neq | exact HsM_neq]).
    assert (Hden2 : sb * sqrt (INR M) <> 0) by
      (apply Rmult_integral_contrapositive; split; [exact Hsb_neq | exact HsM_neq]).
    rewrite <- Hsb_sq.
    field; repeat split; try assumption; try lra; try nra.
Qed.
