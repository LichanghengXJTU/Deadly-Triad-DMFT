From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0260_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_f rho feta feta_next Delta R_act sigma_pi : R)
         (phi_s psi_s psi_s_next i_s kw cw c_pi c_eta : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    kw = sqrt (INR B) * cw ->
    cw = eta_w / (INR B * sqrt (INR N)) ->
    c_pi = eta_pi / (INR B * sqrt (INR M)) ->
    c_eta = eta_f / (INR B * sqrt (INR M)) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((kw / sqrt (INR B)) * (rho * feta * Delta * phi_s)
     + c_pi * (force_pi sigma_pi rho Delta R_act * psi_s)
     + c_eta * (i_s + gamma * rho * feta - feta_next) * psi_s_next
     =
     (eta_w / (INR B * sqrt (INR N))) * (rho * feta * Delta * phi_s)
     + (eta_pi / (INR B * sqrt (INR M))) * (force_pi sigma_pi rho Delta R_act * psi_s)
     + (eta_f / (INR B * sqrt (INR M))) * (i_s + gamma * rho * feta - feta_next) * psi_s_next).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma phi w w_R s s_next
         eta_w eta_pi eta_f rho feta feta_next Delta R_act sigma_pi
         phi_s psi_s psi_s_next i_s kw cw c_pi c_eta
         HN HM HB Hkw Hcw Hcpi Hceta.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hsb : sqrt (INR B) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; exact HB).
    assert (Hkw_div : kw / sqrt (INR B) = cw)
      by (rewrite Hkw; field; exact Hsb).
    rewrite Hkw_div, Hcw, Hcpi, Hceta.
    reflexivity.
Qed.
