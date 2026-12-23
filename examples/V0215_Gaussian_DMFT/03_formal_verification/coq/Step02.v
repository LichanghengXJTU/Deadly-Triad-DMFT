From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0215_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (Bbatch etaw etapi sigpi rho Delta Ract phi_s psi_s : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sigpi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (etaw / (Bbatch * sqrt (INR N)) * (Bbatch * sqrt (INR N)) = etaw) /\
    ((etaw / (sqrt Bbatch * sqrt (INR N)) -
        sqrt Bbatch * (etaw / (Bbatch * sqrt (INR N)))) = 0) /\
    (Bbatch * sqrt (INR N) * (etaw / (Bbatch * sqrt (INR N))) *
        (rho * Delta * phi_s) - etaw * rho * Delta * phi_s = 0) /\
    (sigpi ^ 2 * (rho * Delta * Ract * psi_s / sigpi ^ 2) -
        rho * Delta * Ract * psi_s = 0) /\
    (Bbatch * sqrt (INR M) * (etapi / (Bbatch * sqrt (INR M))) *
        (rho * Delta * Ract * psi_s / sigpi ^ 2) -
        etapi * rho * Delta * Ract * psi_s / sigpi ^ 2 = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         Bbatch etaw etapi sigpi rho Delta Ract phi_s psi_s HN HM HB Hsig.
  assert (HNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
  assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
  assert (HB_nz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
  assert (Hsig_nz : sigpi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (HBsb_nz : sqrt Bbatch <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HB).
  assert (Hsig2 : sigpi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  assert (HprodN : Bbatch * sqrt (INR N) <> 0).
  { apply Rgt_not_eq; apply Rmult_lt_0_compat;
      [exact HB | apply sqrt_lt_R0; exact HN]. }
  assert (HprodM : Bbatch * sqrt (INR M) <> 0).
  { apply Rgt_not_eq; apply Rmult_lt_0_compat;
      [exact HB | apply sqrt_lt_R0; exact HM]. }
  assert (Hprod_sbN : sqrt Bbatch * sqrt (INR N) <> 0).
  { apply Rgt_not_eq; apply Rmult_lt_0_compat;
      [apply sqrt_lt_R0; exact HB | apply sqrt_lt_R0; exact HN]. }
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp. exact HN.
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - set (sb := sqrt Bbatch) in *.
    assert (Hsb_sq : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; exact HB).
    assert (Hsbsq_pos : 0 < sb * sb) by (apply Rmult_lt_0_compat; assumption).
    assert (Hsbsq_nz : sb * sb <> 0) by (apply Rgt_not_eq; exact Hsbsq_pos).
    assert (HsbsqN_nz : sb * sb * sqrt (INR N) <> 0).
    { apply Rgt_not_eq; apply Rmult_lt_0_compat;
        [exact Hsbsq_pos | apply sqrt_lt_R0; exact HN]. }
    rewrite <- Hsb_sq.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
