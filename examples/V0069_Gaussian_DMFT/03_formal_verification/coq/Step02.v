From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0069_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi psi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (HN : 0 < INR N) (HM : 0 < INR M)
         (p : Param3)
         (Bbatch sig_pi rho Delta R_act eta_w eta_pi ka c_mu : R)
         (HB : 0 < Bbatch) (Hcmu : c_mu = 0),
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (Bbatch * sqrt (INR N))) * (rho * Delta * proj_V N phi (p_w p) s)
     + (eta_pi / (Bbatch * sqrt (INR M))) *
         (ka * force_pi sig_pi rho Delta R_act * proj_V M psi (p_pi p) s)
     + c_mu * (rho * Delta * proj_V M psi (p_mu p) s) =
       (eta_w / Bbatch) * (rho * Delta * proj_V N phi (p_w p) s / sqrt (INR N))
     + (eta_pi / Bbatch) *
         (ka * force_pi sig_pi rho Delta R_act * proj_V M psi (p_pi p) s / sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi psi w w_R s s_next HN HM
         p Bbatch sig_pi rho Delta R_act eta_w eta_pi ka c_mu HB Hcmu.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hcmu.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [exact HB | apply sqrt_lt_R0; lra]);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
