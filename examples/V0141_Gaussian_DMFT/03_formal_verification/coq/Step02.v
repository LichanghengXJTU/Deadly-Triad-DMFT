From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0141_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (P : Param3)
         (gamma : R) (phi : nat -> Vec) (w_R : Vec) (s s_next : nat)
         (eta_w eta_pi fstar sig_pi : R)
         (rho_b Delta_b p_b R_b : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s
       + gamma * proj_V N phi (p_w P) s_next
       - proj_V N phi (p_w P) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - p_w P j) (phi s)
        + gamma * dot N (p_w P) (phi s_next))) /\
    (sumN B (fun b =>
         (eta_w / (INR B * sqrt (INR N))) *
           (fstar * rho_b b * Delta_b b * p_b b)
         + (eta_pi / (INR B * sqrt (INR M))) *
           force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) =
     (eta_w / (INR B * sqrt (INR N))) *
       sumN B (fun b => fstar * rho_b b * Delta_b b * p_b b)
     + (eta_pi / (INR B * sqrt (INR M))) *
       sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b))).
Proof.
  intros Y1 Y2 t1 t2 G N M B P gamma phi w_R s s_next
         eta_w eta_pi fstar sig_pi rho_b Delta_b p_b R_b HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).
  - rewrite sumN_plus.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
