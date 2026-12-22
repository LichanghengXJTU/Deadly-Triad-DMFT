From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0011_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_mu Bbatch sig_pi fstar rho Deltab Ract : R)
         (phi_val psi_val : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) /\
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next)) /\
    ((eta_w / (Bbatch * sqrt (INR N))) *
        (fstar * rho * Deltab * phi_val) =
      eta_w * (fstar * rho * Deltab * phi_val) /
        (Bbatch * sqrt (INR N))) /\
    (((eta_pi / (Bbatch * sqrt (INR M))) *
        fstar * (force_pi sig_pi rho Deltab Ract) * psi_val) =
      eta_pi * (fstar * (force_pi sig_pi rho Deltab Ract) * psi_val) /
        (Bbatch * sqrt (INR M))) /\
    (eta_mu = 0 ->
      (eta_mu / (Bbatch * sqrt (INR M))) *
        (fstar * rho * Deltab * psi_val) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi eta_mu Bbatch sig_pi
         fstar rho Deltab Ract phi_val psi_val phi w w_R s s_next
         HN HM HB HS.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - assert (HsqrtN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HsqrtN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsqrtN).
    assert (HB_nz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HdenN : Bbatch * sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsqrtN]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HsqrtM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsqrtM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsqrtM).
    assert (HB_nz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HdenM : Bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsqrtM]).
    assert (Hsig : sig_pi <> 0) by (apply Rgt_not_eq; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HsqrtM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsqrtM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsqrtM).
    assert (HB_nz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HdenM : Bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsqrtM]).
    intro Hmu.
    rewrite Hmu.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
