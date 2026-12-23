From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0195_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
    (G : Y1 -> Y2 -> R)
    (N M : nat) (phi psi : nat -> Vec)
    (w w_R : Vec) (s s_next : nat)
    (P : Param4)
    (gamma eta_w eta_pi eta_f B kc ka rho Delta R_act sig_pi
     i_now feta feta_next : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (B * sqrt (INR N) * (eta_w / (B * sqrt (INR N))) = eta_w) /\
    (B * sqrt (INR M) * (eta_pi / (B * sqrt (INR M))) = eta_pi) /\
    (B * sqrt (INR M) * (eta_f / (B * sqrt (INR M))) = eta_f) /\
    (dot M (p4_pi P) (psi s) * force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act * dot M (p4_pi P) (psi s)) / (sig_pi ^ 2)) /\
    ((eta_w / (B * sqrt (INR N))) *
       (kc * rho * Delta * dot N (p4_w P) (phi s)) +
     (eta_pi / (B * sqrt (INR M))) *
       (ka * rho * Delta * R_act * dot M (p4_pi P) (psi s) / (sig_pi ^ 2)) +
     (eta_f / (B * sqrt (INR M))) *
       ((i_now + gamma * rho * feta - feta_next) *
        dot M (p4_aux P) (psi s_next)) =
     (eta_w * kc * rho * Delta * dot N (p4_w P) (phi s)) /
       (B * sqrt (INR N)) +
     (eta_pi * ka * rho * Delta * R_act * dot M (p4_pi P) (psi s)) /
       (B * sqrt (INR M) * (sig_pi ^ 2)) +
     (eta_f * (i_now + gamma * rho * feta - feta_next) *
      dot M (p4_aux P) (psi s_next)) / (B * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M phi psi w w_R s s_next P
         gamma eta_w eta_pi eta_f B kc ka rho Delta R_act sig_pi
         i_now feta feta_next HN HM HB Hsig.
  assert (HBnz : B <> 0) by lra.
  assert (HsNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsNpos).
  assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsMpos).
  assert (Hsig_nz : sig_pi <> 0) by lra.
  assert (Hsig2pos : 0 < sig_pi ^ 2) by nra.
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2pos).
  assert (HBSNpos : 0 < B * sqrt (INR N)) by (apply Rmult_lt_0_compat; [exact HB | exact HsNpos]).
  assert (HBSN : B * sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HBSNpos).
  assert (HBSMpos : 0 < B * sqrt (INR M)) by (apply Rmult_lt_0_compat; [exact HB | exact HsMpos]).
  assert (HBSM : B * sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HBSMpos).
  assert (HBSM_sig2pos : 0 < B * sqrt (INR M) * sig_pi ^ 2) by (apply Rmult_lt_0_compat; [exact HBSMpos | exact Hsig2pos]).
  assert (HBSM_sig2 : B * sqrt (INR M) * sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact HBSM_sig2pos).
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - field; repeat split; assumption.
  - field; repeat split; assumption.
  - field; repeat split; assumption.
  - unfold force_pi; field; repeat split; assumption.
  - field; repeat split; assumption.
Qed.
