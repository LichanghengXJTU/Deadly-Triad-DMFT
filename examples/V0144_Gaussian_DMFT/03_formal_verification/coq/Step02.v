From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0144_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma sig_pi rho Delta etaw etapi etaf fstar feta fetap isp B_batch : R)
         (phi psi : nat -> Vec) (w w_R : Vec) (p : Param4) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_batch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ (((etaw / (B_batch * sqrt (INR N))) *
           (fstar * rho * Delta * dot N (p4_w p) (phi s)) +
         (etapi / (B_batch * sqrt (INR M))) *
           (feta * rho * Delta * dot M (p4_mu p) (psi s) *
              dot M (p4_pi p) (psi s) / sig_pi ^ 2) +
         (etaf / (B_batch * sqrt (INR M))) *
           ((isp + gamma * rho * feta - fetap) * dot M (p4_aux p) (psi s_next)))
        =
        (etaw * fstar * rho * Delta * dot N (p4_w p) (phi s) /
           (B_batch * sqrt (INR N)) +
         etapi * feta * rho * Delta * dot M (p4_mu p) (psi s) *
           dot M (p4_pi p) (psi s) /
           ((B_batch * sqrt (INR M)) * sig_pi ^ 2) +
         etaf * (isp + gamma * rho * feta - fetap) *
           dot M (p4_aux p) (psi s_next) /
           (B_batch * sqrt (INR M)))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma sig_pi rho Delta etaw etapi etaf fstar feta fetap isp B_batch phi psi w w_R p s s_next HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
