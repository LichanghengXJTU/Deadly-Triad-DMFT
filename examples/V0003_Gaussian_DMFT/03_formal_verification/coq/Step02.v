From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0003_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (B_r eta_w sig_pi rho Delta R_act psi fstar : R),
    0 < INR N ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    ((sqrt B_r * (eta_w / (B_r * sqrt (INR N))) * (rho * Delta * psi)
        = (eta_w / (sqrt B_r * sqrt (INR N))) * (rho * Delta * psi)) /\
     (fstar * force_pi sig_pi rho Delta R_act * psi
        = (fstar / sig_pi ^ 2) * (rho * Delta * R_act * psi))).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next B_r eta_w sig_pi rho Delta R_act psi fstar HN HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sB := sqrt B_r).
    assert (HsBsq : sB * sB = B_r) by (unfold sB; apply sqrt_sqrt; lra).
    assert (HBs : 0 < sB) by (unfold sB; apply sqrt_lt_R0; lra).
    assert (HNs : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    rewrite <- HsBsq.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - unfold force_pi.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; nra).
Qed.
