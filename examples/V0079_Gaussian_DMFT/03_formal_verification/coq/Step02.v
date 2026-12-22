From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0079_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
     (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
     G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
     (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
  /\
  (forall (N M : nat)
     (Bbatch sig_pi rho Delta R_act eta_w eta_pi eta_mu eta_f : R)
     (P : Param4) (phi_w phi_pi phi_mu phi_eta : Vec),
     0 < Bbatch ->
     0 < sig_pi ->
     0 < INR N ->
     0 < INR M ->
     eta_mu = 0 ->
     (eta_w / (Bbatch * sqrt (INR N))) *
       (rho * Delta * dot N (p4_w P) phi_w)
     + (eta_pi / (Bbatch * sqrt (INR M))) *
         (force_pi sig_pi rho Delta R_act * dot M (p4_pi P) phi_pi)
     + (eta_mu / (Bbatch * sqrt (INR M))) * dot M (p4_mu P) phi_mu
     + (eta_f / (Bbatch * sqrt (INR M))) * dot M (p4_aux P) phi_eta
     =
     (eta_w * (rho * Delta * dot N (p4_w P) phi_w)) /
       (Bbatch * sqrt (INR N))
     + (eta_pi *
          (force_pi sig_pi rho Delta R_act * dot M (p4_pi P) phi_pi)) /
         (Bbatch * sqrt (INR M))
     + (eta_f * dot M (p4_aux P) phi_eta) /
         (Bbatch * sqrt (INR M))).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    apply eq06_dirac_embedding_elimination.
  - intros N gamma phi w w_R s s_next HN.
    apply eq03_v0001_td_residual_decomp.
    exact HN.
  - intros N M Bbatch sig_pi rho Delta R_act eta_w eta_pi eta_mu eta_f
      P phi_w phi_pi phi_mu phi_eta HB Hsig HN HM Hmu.
    assert (HBN : Bbatch * sqrt (INR N) <> 0).
    { apply Rgt_not_eq.
      apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]. }
    assert (HBM : Bbatch * sqrt (INR M) <> 0).
    { apply Rgt_not_eq.
      apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]. }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { apply Rgt_not_eq. nra. }
    rewrite Hmu.
    unfold force_pi.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
