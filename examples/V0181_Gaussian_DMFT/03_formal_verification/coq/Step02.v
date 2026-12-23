From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0181_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
     = G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
     = / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s)
        + gamma * dot N w (phi s_next)))
  /\
  (forall (N B_r : nat) (eta_w : R) (k_c rho Delta : nat -> R)
          (phi_b : nat -> Vec) (j : nat),
     sumN B_r (fun b =>
       (eta_w / (INR B_r * sqrt (INR N)))
       * (k_c b * rho b * Delta b * phi_b b j))
     = (eta_w / (INR B_r * sqrt (INR N)))
       * sumN B_r (fun b => k_c b * rho b * Delta b * phi_b b j))
  /\
  (forall (M B_r : nat) (eta_pi sig_pi : R)
          (k_a rho Delta R_act : nat -> R)
          (psi_b : nat -> Vec) (j : nat),
     sumN B_r (fun b =>
       (eta_pi / (INR B_r * sqrt (INR M)))
       * (k_a b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi_b b j))
     = (eta_pi / (INR B_r * sqrt (INR M)))
       * sumN B_r (fun b =>
           k_a b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi_b b j))
  /\
  (forall (M : nat) (eta_mu : R) (theta_pi theta_mu : Vec),
     sumN M (fun j => eta_mu * (theta_pi j - theta_mu j))
     = eta_mu * (sumN M theta_pi - sumN M theta_mu)).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros N B_r eta_w k_c rho Delta phi_b j.
    apply sumN_scale_l.
  - intros M B_r eta_pi sig_pi k_a rho Delta R_act psi_b j.
    apply sumN_scale_l.
  - intros M eta_mu theta_pi theta_mu.
    rewrite sumN_scale_l, sumN_minus.
    reflexivity.
Qed.
