From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0226_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma etaw etapi bbatch sigpi sigmu kc ka rho deltav tau xi phiv psiv : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < bbatch ->
    0 < sigpi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (((sqrt bbatch * (etaw / (bbatch * sqrt (INR N)))) *
         (kc * rho * deltav * phiv) / sqrt bbatch) +
     ((etapi / (bbatch * sqrt (INR M))) *
         (ka * force_pi sigpi rho deltav (tau + sigmu * xi) * psiv)) =
     (etaw * (kc * rho * deltav * phiv) / (bbatch * sqrt (INR N))) +
     (etapi * (ka * rho * deltav * (tau + sigmu * xi) * psiv) /
        (bbatch * sqrt (INR M) * sigpi ^ 2))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma etaw etapi bbatch sigpi sigmu kc ka rho deltav tau xi phiv psiv phi w w_R s s_next HN HM HB Hs.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    assert (HB_nz : bbatch <> 0) by lra.
    assert (Hsig_nz : sigpi <> 0) by lra.
    assert (Hsig2_nz : sigpi ^ 2 <> 0) by
      (replace (sigpi ^ 2) with (sigpi * sigpi) by ring;
       apply Rgt_not_eq; apply Rmult_lt_0_compat; lra).
    assert (HsqrtB_nz : sqrt bbatch <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HsqrtN_nz : sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HsqrtM_nz : sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HBN_nz : bbatch * sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
    assert (HBM_nz : bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
    assert (HBMpi_nz : bbatch * sqrt (INR M) * sigpi ^ 2 <> 0) by
      (replace (bbatch * sqrt (INR M) * sigpi ^ 2)
         with ((bbatch * sqrt (INR M)) * (sigpi * sigpi)) by ring;
       apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]
       | apply Rmult_lt_0_compat; lra]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
