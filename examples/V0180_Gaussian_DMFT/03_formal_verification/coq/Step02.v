From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0180_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (Bbatch sig_pi eta_w eta_pi k_cw k_ca rho Delta R_act phis psis : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                         gamma * dot N w (phi s_next))) /\
    ((eta_w / (Bbatch * sqrt (INR N))) *
        (Bbatch * (k_cw * rho * Delta * phis)) =
       eta_w * (k_cw * rho * Delta * phis) / sqrt (INR N)) /\
    ((eta_pi / (Bbatch * sqrt (INR M))) *
        (Bbatch * (k_ca * force_pi sig_pi rho Delta R_act * psis)) =
       eta_pi * (k_ca * force_pi sig_pi rho Delta R_act * psis) / sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         Bbatch sig_pi eta_w eta_pi k_cw k_ca rho Delta R_act phis psis
         HN HM HB Hsig.
  assert (HBN : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HsN : sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
  assert (HsM : sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
  assert (HdenN : Bbatch * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
        [exact HB | apply sqrt_lt_R0; exact HN]).
  assert (HdenM : Bbatch * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
        [exact HB | apply sqrt_lt_R0; exact HM]).
  assert (HsigN : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - field; repeat split; try exact HBN; try exact HsN;
      try exact HdenN; try exact HsigN; try exact Hsig2;
      try lra; try nra.
  - field; repeat split; try exact HBN; try exact HsM;
      try exact HdenM; try exact HsigN; try exact Hsig2;
      try lra; try nra.
Qed.
