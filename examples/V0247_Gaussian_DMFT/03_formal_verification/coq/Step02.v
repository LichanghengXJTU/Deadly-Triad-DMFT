From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0247_step02_dirac_embedding_and_td_decomp :
  (forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  (forall (eta_w eta_pi B : R) (N M : nat)
          (F_w F_pi c_w c_pi kappa_w kappa_pi : R),
      0 < B ->
      0 < INR N ->
      0 < INR M ->
      c_w = eta_w / (B * sqrt (INR N)) ->
      c_pi = eta_pi / (B * sqrt (INR M)) ->
      kappa_w = sqrt B * c_w ->
      kappa_pi = sqrt B * c_pi ->
      eta_w / (B * sqrt (INR N)) * F_w +
      eta_pi / (B * sqrt (INR M)) * F_pi =
      (kappa_w / sqrt B) * F_w + (kappa_pi / sqrt B) * F_pi).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros; apply eq06_dirac_embedding_elimination.
  - intros; apply eq03_v0001_td_residual_decomp; assumption.
  - intros eta_w eta_pi B N M F_w F_pi c_w c_pi kappa_w kappa_pi
           HB HN HM Hcw Hcpi Hkw Hkpi.
    rewrite Hkw, Hcw, Hkpi, Hcpi.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; lra).
Qed.
