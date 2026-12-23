From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w : R) (B N : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition step02_cpi (eta_pi : R) (B M : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Theorem v0207_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (B M : nat) (eta_w eta_pi : R)
         (k_c sig_pi : R)
         (rho Delta R_act phi_b psi_b : nat -> R),
  0 < INR N ->
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
   / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  (sumN B (fun b =>
      step02_cw eta_w B N * (k_c * rho b * Delta b * phi_b b) +
      step02_cpi eta_pi B M * (force_pi sig_pi (rho b) (Delta b) (R_act b) * psi_b b))
   =
   step02_cw eta_w B N * sumN B (fun b => k_c * rho b * Delta b * phi_b b) +
   step02_cpi eta_pi B M * sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * psi_b b)).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next B M eta_w eta_pi k_c sig_pi rho Delta R_act phi_b psi_b HN.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - rewrite sumN_plus.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
