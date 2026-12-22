From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0090_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi Bbatch sig_pi rho Delta R_act k_a k_c : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (Bbatch * (eta_w / (Bbatch * sqrt (INR N))) * (k_c * rho * Delta) =
     eta_w / sqrt (INR N) * (k_c * rho * Delta)) /\
    (Bbatch * (eta_pi / (Bbatch * sqrt (INR M))) *
       (k_a * force_pi sig_pi rho Delta R_act) =
     eta_pi / sqrt (INR M) *
       (k_a * (rho * Delta * R_act / (sig_pi ^ 2)))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         eta_w eta_pi Bbatch sig_pi rho Delta R_act k_a k_c HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBnz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsN : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
    assert (HBN : Bbatch * sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HN]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - assert (HBnz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsM : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
    assert (HBM : Bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HM]).
    assert (HsigNz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
    assert (Hsig2pos : 0 < sig_pi ^ 2) by (simpl; nra).
    assert (Hsig2Nz : sig_pi ^ 2 <> 0)
      by (apply Rgt_not_eq; exact Hsig2pos).
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
