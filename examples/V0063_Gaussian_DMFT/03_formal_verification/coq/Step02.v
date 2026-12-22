From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0063_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (gamma : R) (phi psi : nat -> Vec)
         (P : Param4) (w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_f sig_pi rho Delta R_act k_a k_c i_next : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    sig_pi ^ 2 <> 0 ->
    k_c = 1 + dot M (p4_aux P) (psi s) / sqrt (INR M) ->
    (dirac_eval s
       (fun y1 : nat =>
          dirac_eval s_next
            (fun y2 : nat =>
               dot N (p4_w P) (phi y1) + dot N (p4_w P) (phi y2)))
     = dot N (p4_w P) (phi s) + dot N (p4_w P) (phi s_next))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi (p4_w P) s_next
          - proj_V N phi (p4_w P) s
        = / sqrt (INR N) *
            (dot N (fun j => w_R j - (p4_w P) j) (phi s)
             + gamma * dot N (p4_w P) (phi s_next)))
    /\ (k_a * force_pi sig_pi rho Delta R_act
        = k_a * rho * Delta * R_act / sig_pi ^ 2)
    /\ (eta_w = (eta_w / (INR B * sqrt (INR N))) * (INR B * sqrt (INR N)))
    /\ (eta_pi = (eta_pi / (INR B * sqrt (INR M))) * (INR B * sqrt (INR M)))
    /\ (eta_f = (eta_f / (INR B * sqrt (INR M))) * (INR B * sqrt (INR M)))
    /\ (k_c * rho * Delta
        = (1 + dot M (p4_aux P) (psi s) / sqrt (INR M)) * rho * Delta)
    /\ (i_next + gamma * rho * (1 + dot M (p4_aux P) (psi s) / sqrt (INR M))
          - (1 + dot M (p4_aux P) (psi s_next) / sqrt (INR M))
        = i_next - 1 + gamma * rho
          + gamma * rho * (dot M (p4_aux P) (psi s) / sqrt (INR M))
          - dot M (p4_aux P) (psi s_next) / sqrt (INR M)).
Proof.
  intros N M B gamma phi psi P w_R s s_next
         eta_w eta_pi eta_f sig_pi rho Delta R_act k_a k_c i_next
         HN HM HB Hsign Hsig2 Hkc.
  assert (HBnz : INR B <> 0) by (intro H; lra).
  assert (HNsw : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HMsw : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HNden : INR B * sqrt (INR N) <> 0)
    by (intro H; apply Rmult_integral in H; destruct H as [H1 | H2];
        [apply HBnz; exact H1 | apply HNsw; exact H2]).
  assert (HMden : INR B * sqrt (INR M) <> 0)
    by (intro H; apply Rmult_integral in H; destruct H as [H1 | H2];
        [apply HBnz; exact H1 | apply HMsw; exact H2]).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination s (fun _ : nat => s_next)
             (fun y1 y2 : nat =>
                dot N (p4_w P) (phi y1) + dot N (p4_w P) (phi y2))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w P) w_R s s_next HN).
  - unfold force_pi; field; try exact Hsig2; try exact Hsign; try lra; try nra.
  - field; try exact HNden; try exact HBnz; try exact HNsw; try lra; try nra.
  - field; try exact HMden; try exact HBnz; try exact HMsw; try lra; try nra.
  - field; try exact HMden; try exact HBnz; try exact HMsw; try lra; try nra.
  - rewrite Hkc. reflexivity.
  - set (X := dot M (p4_aux P) (psi s) / sqrt (INR M)).
    set (Y := dot M (p4_aux P) (psi s_next) / sqrt (INR M)).
    ring.
Qed.
