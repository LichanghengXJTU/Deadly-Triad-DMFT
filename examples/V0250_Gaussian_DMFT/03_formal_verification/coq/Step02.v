From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0250_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma eta_w eta_pi Bbatch : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (sig_pi rho Delta R_act F_w : R),
    0 < INR N ->
    0 < INR M ->
    Bbatch <> 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (Bbatch * ((eta_w / (Bbatch * sqrt (INR N))) * F_w) +
     Bbatch * ((eta_pi / (Bbatch * sqrt (INR M))) * force_pi sig_pi rho Delta R_act)
     =
     (eta_w / sqrt (INR N)) * F_w +
     (eta_pi / sqrt (INR M)) * force_pi sig_pi rho Delta R_act).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi Bbatch phi w w_R s s_next sig_pi rho Delta R_act F_w HN HM HB.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (F_pi := force_pi sig_pi rho Delta R_act).
    assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HB_sN : Bbatch * sqrt (INR N) <> 0).
    { intro Hc. destruct (Rmult_integral Bbatch (sqrt (INR N)) Hc) as [H1 | H1].
      - exact (HB H1).
      - exact (HsN H1). }
    assert (HB_sM : Bbatch * sqrt (INR M) <> 0).
    { intro Hc. destruct (Rmult_integral Bbatch (sqrt (INR M)) Hc) as [H1 | H1].
      - exact (HB H1).
      - exact (HsM H1). }
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
