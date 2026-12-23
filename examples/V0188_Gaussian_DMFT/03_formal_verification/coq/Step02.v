From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0188_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (HN : 0 < INR N) (HM : 0 < INR M)
         (gamma etaw etapi etaf B_r : R) (HB : B_r <> 0)
         (phi : nat -> Vec) (w_R : Vec) (X : Param4)
         (s s_next : nat)
         (psi_s psi_sp phis : Vec)
         (rho Delta R_act fstar feta_s feta_sp i_next inv_sig_pi2 : R),
  (
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
  ) /\
  (
    proj_V N phi w_R s + gamma * proj_V N phi (p4_w X) s_next - proj_V N phi (p4_w X) s =
    / sqrt (INR N) *
      (dot N (fun j => w_R j - (p4_w X) j) (phi s) + gamma * dot N (p4_w X) (phi s_next))
  ) /\
  (
    etaw / (B_r * sqrt (INR N)) *
      (B_r * (fstar * rho * Delta * dot N phis phis))
    = etaw / sqrt (INR N) * (fstar * rho * Delta * dot N phis phis)
    /\
    etapi / (B_r * sqrt (INR M)) *
      (B_r * (feta_s * rho * Delta * R_act * inv_sig_pi2 * dot M (p4_pi X) psi_s))
    = etapi / sqrt (INR M) *
      (feta_s * rho * Delta * R_act * inv_sig_pi2 * dot M (p4_pi X) psi_s)
    /\
    etaf / (B_r * sqrt (INR M)) *
      (B_r * ((i_next + gamma * rho * feta_s - feta_sp) * dot M (p4_aux X) psi_sp))
    = etaf / sqrt (INR M) *
      ((i_next + gamma * rho * feta_s - feta_sp) * dot M (p4_aux X) psi_sp)
  ).
Proof.
  intros Y1 Y2 t1 t2 G N M HN HM gamma etaw etapi etaf B_r HB phi w_R X s s_next psi_s psi_sp phis rho Delta R_act fstar feta_s feta_sp i_next inv_sig_pi2.
  assert (HsqrtN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact HN. }
  assert (HsqrtM : sqrt (INR M) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact HM. }
  assert (HBN : B_r * sqrt (INR N) <> 0).
  { intro H; apply Rmult_integral in H; destruct H as [H1 | H1]; [exact (HB H1) | exact (HsqrtN H1)]. }
  assert (HBM : B_r * sqrt (INR M) <> 0).
  { intro H; apply Rmult_integral in H; destruct H as [H1 | H1]; [exact (HB H1) | exact (HsqrtM H1)]. }
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w X) w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; lra); try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; lra); try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq; lra); try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
