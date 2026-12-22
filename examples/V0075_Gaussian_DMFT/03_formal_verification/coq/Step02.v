From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0075_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat) (eta_w eta_pi gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (rho Delta R_act f_star sig_pi phi_val psi_val : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((sqrt (INR Bbatch) * (eta_w / INR Bbatch / sqrt (INR N))) *
        (f_star * rho * Delta * phi_val)
     + (sqrt (INR Bbatch) * (eta_pi / INR Bbatch / sqrt (INR M))) *
        (force_pi sig_pi rho Delta R_act * psi_val)
     =
     (eta_w * f_star * rho * Delta * phi_val) / sqrt (INR Bbatch) / sqrt (INR N)
     + ((eta_pi * rho * Delta * R_act * psi_val) / sig_pi ^ 2) /
         sqrt (INR Bbatch) / sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch eta_w eta_pi gamma phi w w_R s s_next rho Delta R_act f_star sig_pi phi_val psi_val HN HM HB Hspi.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sb := sqrt (INR Bbatch)).
    assert (Hsb_sq : sb * sb = INR Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsb_nz : sb <> 0) by lra.
    assert (Hsb2_nz : sb * sb <> 0) by (apply Rgt_not_eq; nra).
    assert (Hsig2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
    assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    replace (INR Bbatch) with (sb * sb) by lra.
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
