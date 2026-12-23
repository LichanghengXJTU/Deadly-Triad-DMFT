From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w Bbatch : R) (N : nat) : R :=
  eta_w / (Bbatch * sqrt (INR N)).

Definition step02_kw (Bbatch eta_w : R) (N : nat) : R :=
  sqrt Bbatch * step02_cw eta_w Bbatch N.

Definition step02_cpi (eta_pi Bbatch : R) (M : nat) : R :=
  eta_pi / (Bbatch * sqrt (INR M)).

Definition step02_cmu (eta_mu : R) : R := eta_mu.

Definition step02_Fw (kc rho Delta phi_val : R) : R :=
  kc * rho * Delta * phi_val.

Definition step02_Fpi (ka rho Delta R_act psi_val sig_pi : R) : R :=
  ka * rho * Delta * R_act * psi_val / (sig_pi ^ 2).

Definition step02_Fmu (thpin thmun : R) : R :=
  thpin - thmun.

Theorem v0156_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_mu Bbatch kc ka rho Delta R_act psi_val sig_pi
          thpin thmun phi_val : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s)
           + gamma * dot N w (phi s_next)))
    /\ (step02_cw eta_w Bbatch N * step02_Fw kc rho Delta phi_val
       = (eta_w / Bbatch) * kc * rho * Delta * phi_val / sqrt (INR N))
    /\ (step02_kw Bbatch eta_w N * step02_Fw kc rho Delta phi_val / sqrt Bbatch
       = step02_cw eta_w Bbatch N * step02_Fw kc rho Delta phi_val)
    /\ (step02_cpi eta_pi Bbatch M * step02_Fpi ka rho Delta R_act psi_val sig_pi
       = (eta_pi / Bbatch) * ka * rho * Delta * R_act * psi_val
         / (sqrt (INR M) * sig_pi ^ 2))
    /\ (step02_cmu eta_mu * step02_Fmu thpin thmun
       = eta_mu * thpin - eta_mu * thmun).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         eta_w eta_pi eta_mu Bbatch kc ka rho Delta R_act psi_val sig_pi
         thpin thmun phi_val HN HM HB Hsig.
  assert (HsqrtNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (HsqrtMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsqrtBpos : 0 < sqrt Bbatch) by (apply sqrt_lt_R0; lra).
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold step02_cw, step02_Fw.
    field; repeat split; try lra; try assumption;
      try (apply Rgt_not_eq; assumption);
      try (apply Rgt_not_eq; nra).
  - unfold step02_kw, step02_cw, step02_Fw.
    field; repeat split; try lra; try assumption;
      try (apply Rgt_not_eq; assumption);
      try (apply Rgt_not_eq; nra).
  - unfold step02_cpi, step02_Fpi.
    field; repeat split; try lra; try assumption;
      try (apply Rgt_not_eq; assumption);
      try (apply Rgt_not_eq; nra).
  - unfold step02_cmu, step02_Fmu.
    ring.
Qed.
