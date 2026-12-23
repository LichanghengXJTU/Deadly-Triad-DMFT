From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0155_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi eta_mu rho sig_pi kc ka : R)
         (theta_pi theta_mu : Vec)
         (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (Delta_b R_b psi_b : nat -> R)
         (a : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    (dirac_eval a (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G a (t2 a)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (sumN B
       (fun b =>
          ((eta_w / (INR B * sqrt (INR N))) * kc * rho) *
            (Delta_b b * proj_V N phi w_R s)) =
     ((eta_w / (INR B * sqrt (INR N))) * kc * rho) *
       sumN B (fun b => Delta_b b * proj_V N phi w_R s)) /\
    (sumN B
       (fun b =>
          ((eta_pi / (INR B * sqrt (INR M))) * ka) *
            (force_pi sig_pi rho (Delta_b b) (R_b b) * psi_b b)) =
     ((eta_pi / (INR B * sqrt (INR M))) * ka) *
       sumN B (fun b => force_pi sig_pi rho (Delta_b b) (R_b b) * psi_b b)) /\
    (sumN N (fun n => eta_mu * (theta_pi n - theta_mu n)) =
     eta_mu * (sumN N theta_pi - sumN N theta_mu)).
Proof.
  intros N M B gamma eta_w eta_pi eta_mu rho sig_pi kc ka theta_pi theta_mu
         phi w w_R s s_next Delta_b R_b psi_b a t2 G HN.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - apply sumN_scale_l.
  - apply sumN_scale_l.
  - rewrite sumN_scale_l, sumN_minus.
    reflexivity.
Qed.
