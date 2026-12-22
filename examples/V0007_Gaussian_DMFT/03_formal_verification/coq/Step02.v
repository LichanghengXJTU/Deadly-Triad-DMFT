From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0007_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_mu Bbatch sig_pi rho Delta R_act phi_feat kc ka : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    Bbatch <> 0 ->
    sig_pi <> 0 ->
    eta_mu = 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (Bbatch * sqrt (INR N))) * (kc * rho * Delta * phi_feat) =
     eta_w * kc * rho * Delta * phi_feat / (Bbatch * sqrt (INR N))) /\
    ((eta_pi / (Bbatch * sqrt (INR M))) * (ka * force_pi sig_pi rho Delta R_act) =
     eta_pi * ka * (rho * Delta * R_act / sig_pi ^ 2) / (Bbatch * sqrt (INR M))) /\
    ((eta_mu * force_pi sig_pi rho Delta R_act) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi eta_mu Bbatch sig_pi rho Delta R_act phi_feat kc ka phi w w_R s s_next HN HM HB Hsig Heta_mu.
  assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (Hsig2 : sig_pi ^ 2 <> 0) by
    (replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring;
     intro H; apply Rmult_integral in H; destruct H as [H|H]; exact (Hsig H)).
  assert (HBN : Bbatch * sqrt (INR N) <> 0) by
    (intro H; apply Rmult_integral in H; destruct H as [H|H]; [exact (HB H) | exact (HsN H)]).
  assert (HBM : Bbatch * sqrt (INR M) <> 0) by
    (intro H; apply Rmult_integral in H; destruct H as [H|H]; [exact (HB H) | exact (HsM H)]).
  assert (HBMpi : sig_pi ^ 2 * (Bbatch * sqrt (INR M)) <> 0) by
    (intro H; apply Rmult_integral in H; destruct H as [H|H];
     [exact (Hsig2 H) | exact (HBM H)]).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold force_pi; field; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite Heta_mu; ring.
Qed.
