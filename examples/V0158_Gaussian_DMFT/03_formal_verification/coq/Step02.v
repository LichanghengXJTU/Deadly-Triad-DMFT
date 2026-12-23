From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (Bb eta_w : R) (N : nat) : R :=
  eta_w / (Bb * sqrt (INR N)).

Definition Step02_cpi (Bb eta_pi : R) (M : nat) : R :=
  eta_pi / (Bb * sqrt (INR M)).

Definition Step02_ceta (Bb eta_f : R) (M : nat) : R :=
  eta_f / (Bb * sqrt (INR M)).

Definition Step02_force_w (N : nat) (rho Delta : R) (P : Param4) (phis : Vec) : R :=
  rho * Delta * dot N (p4_w P) phis.

Definition Step02_force_piA
  (M : nat) (sig_pi rho Delta Ract fetaS : R) (P : Param4) (psis : Vec) : R :=
  fetaS * force_pi sig_pi rho Delta Ract * dot M (p4_pi P) psis.

Definition Step02_force_piB
  (M : nat) (sig_pi rho Delta Ract fetaS : R) (P : Param4) (psis : Vec) : R :=
  fetaS * rho * Delta * (Ract / (sig_pi ^ 2)) * dot M (p4_pi P) psis.

Definition Step02_force_etaA
  (M : nat) (i0 gamma rho fetaS fetaP : R) (P : Param4) (psi_next : Vec) : R :=
  (i0 + gamma * rho * fetaS - fetaP) * dot M (p4_aux P) psi_next.

Definition Step02_force_etaB
  (M : nat) (i0 gamma rho fetaS fetaP : R) (P : Param4) (psi_next : Vec) : R :=
  i0 * dot M (p4_aux P) psi_next
  + gamma * rho * fetaS * dot M (p4_aux P) psi_next
  - fetaP * dot M (p4_aux P) psi_next.

Definition Step02_force_mu (N : nat) (P : Param4) (phis : Vec) : R :=
  dot N (p4_pi P) phis - dot N (p4_mu P) phis.

Definition Step02_totalA
  (N M : nat)
  (Bb sig_pi eta_w eta_pi eta_f eta_mu rho Delta Ract gamma fetaS i0 fetaP : R)
  (P : Param4) (phis psis psi_next : Vec) : R :=
  Step02_cw Bb eta_w N * Step02_force_w N rho Delta P phis
  + Step02_cpi Bb eta_pi M * Step02_force_piA M sig_pi rho Delta Ract fetaS P psis
  + Step02_ceta Bb eta_f M * Step02_force_etaA M i0 gamma rho fetaS fetaP P psi_next
  + eta_mu * Step02_force_mu N P phis.

Definition Step02_totalB
  (N M : nat)
  (Bb sig_pi eta_w eta_pi eta_f eta_mu rho Delta Ract gamma fetaS i0 fetaP : R)
  (P : Param4) (phis psis psi_next : Vec) : R :=
  (sqrt Bb * Step02_cw Bb eta_w N / sqrt Bb) * Step02_force_w N rho Delta P phis
  + Step02_cpi Bb eta_pi M * Step02_force_piB M sig_pi rho Delta Ract fetaS P psis
  + Step02_ceta Bb eta_f M * Step02_force_etaB M i0 gamma rho fetaS fetaP P psi_next
  + eta_mu * Step02_force_mu N P phis.

Theorem v0158_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (Gf : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma Bb sig_pi eta_w eta_pi eta_f eta_mu rho Delta Ract
          fetaS i0 fetaP : R)
         (phi : nat -> Vec) (w w_R : Vec) (P : Param4)
         (phis psis psi_next : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bb ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => Gf y1 y2)) =
       Gf t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (Step02_totalA N M Bb sig_pi eta_w eta_pi eta_f eta_mu rho Delta Ract
       gamma fetaS i0 fetaP P phis psis psi_next =
     Step02_totalB N M Bb sig_pi eta_w eta_pi eta_f eta_mu rho Delta Ract
       gamma fetaS i0 fetaP P phis psis psi_next).
Proof.
  intros Y1 Y2 t1 t2 Gf N M gamma Bb sig_pi eta_w eta_pi eta_f eta_mu rho Delta Ract
         fetaS i0 fetaP phi w w_R P phis psis psi_next s s_next HN HM HBb Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - unfold Step02_totalA, Step02_totalB, Step02_cw, Step02_cpi, Step02_ceta,
            Step02_force_w, Step02_force_piA, Step02_force_piB,
            Step02_force_etaA, Step02_force_etaB, Step02_force_mu, force_pi.
    assert (HsqrtN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HsqrtM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsqrtBb_pos : 0 < sqrt Bb) by (apply sqrt_lt_R0; exact HBb).
    assert (Hsig2_pos : 0 < sig_pi ^ 2) by nra.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
