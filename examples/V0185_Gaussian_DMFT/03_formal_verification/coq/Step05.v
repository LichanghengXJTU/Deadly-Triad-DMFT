From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_H_DD (N : nat) (KB : KernelBlocks) (inv_sN gamma : R)
    (w_R : Vec) (X : Param3) : R :=
  h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X).

Definition step05_H_Dt (N M : nat) (KB : KernelBlocks)
    (inv_sN inv_sM gamma : R) (w_R : Vec) (X : Param3) : R :=
  h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X).

Definition step05_H_tt (M : nat) (KB : KernelBlocks) (inv_sM : R)
    (X : Param3) : R :=
  h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X).

Definition step05_U_wD (N : nat) (KB : KernelBlocks) (inv_sN gamma : R)
    (w_R : Vec) (X Xhat : Param3) : R :=
  r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat).

Definition step05_U_wt (N M : nat) (KB : KernelBlocks) (inv_sM : R)
    (X Xhat : Param3) : R :=
  r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X).

Definition step05_U_piD (N M : nat) (KB : KernelBlocks) (inv_sN gamma : R)
    (w_R : Vec) (X Xhat : Param3) : R :=
  r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat).

Definition step05_U_pit (M : nat) (KB : KernelBlocks) (inv_sM : R)
    (X Xhat : Param3) : R :=
  r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat).

Definition step05_U_muD (N M : nat) (KB : KernelBlocks) (inv_sN gamma : R)
    (w_R : Vec) (X Xhat : Param3) : R :=
  r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat).

Definition step05_U_mut (M : nat) (KB : KernelBlocks) (inv_sM : R)
    (X Xhat : Param3) : R :=
  r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat).

Definition step05_Q_ww (N : nat) (KB : KernelBlocks) (Xhat : Param3) : R :=
  blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat).

Definition step05_Q_pipi (M : nat) (KB : KernelBlocks) (Xhat : Param3) : R :=
  blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat).

Definition step05_Q_mumu (M : nat) (KB : KernelBlocks) (Xhat : Param3) : R :=
  blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat).

Definition step05_Q_wpi (N M : nat) (KB : KernelBlocks) (Xhat : Param3) : R :=
  blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat).

Definition step05_Q_wmu (N M : nat) (KB : KernelBlocks) (Xhat : Param3) : R :=
  blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat).

Definition step05_Q_pimu (M : nat) (KB : KernelBlocks) (Xhat : Param3) : R :=
  blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat).

Definition step05_S_grouped (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3) : R :=
  (- (1 / 2) * (yD ^ 2) * step05_H_DD N KB inv_sN gamma w_R X
   - yD * ytau * step05_H_Dt N M KB inv_sN inv_sM gamma w_R X
   - (1 / 2) * (ytau ^ 2) * step05_H_tt M KB inv_sM X)
  +
  (- (cw * Fw) * yD * step05_U_wD N KB inv_sN gamma w_R X Xhat
   - (cw * Fw) * ytau * step05_U_wt N M KB inv_sM X Xhat
   - (cpi * Fpi) * yD * step05_U_piD N M KB inv_sN gamma w_R X Xhat
   - (cpi * Fpi) * ytau * step05_U_pit M KB inv_sM X Xhat
   - (cmu * Fmu) * yD * step05_U_muD N M KB inv_sN gamma w_R X Xhat
   - (cmu * Fmu) * ytau * step05_U_mut M KB inv_sM X Xhat)
  +
  (- (1 / 2) * (cw ^ 2) * (Fw ^ 2) * step05_Q_ww N KB Xhat
   - (1 / 2) * (cpi ^ 2) * (Fpi ^ 2) * step05_Q_pipi M KB Xhat
   - (1 / 2) * (cmu ^ 2) * (Fmu ^ 2) * step05_Q_mumu M KB Xhat
   - cw * cpi * (Fw * Fpi) * step05_Q_wpi N M KB Xhat
   - cw * cmu * (Fw * Fmu) * step05_Q_wmu N M KB Xhat
   - cpi * cmu * (Fpi * Fmu) * step05_Q_pimu M KB Xhat).

Theorem v0185_step05_grouped_order_parameters
    (N M B : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R Gw Gpi Gmu kc ka cww cwp cwm cpp cpm cmm : Vec)
    (X Xhat : Param3) :
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
   = step05_S_grouped N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
  /\
  (sumN B (fun b : nat =>
      cww b * (kc b * Gw b) ^ 2
    + 2 * cwp b * (kc b * Gw b) * (ka b * Gpi b)
    + 2 * cwm b * (kc b * Gw b) * Gmu b
    + cpp b * (ka b * Gpi b) ^ 2
    + 2 * cpm b * (ka b * Gpi b) * Gmu b
    + cmm b * (Gmu b) ^ 2)
   =
   sumN B (fun b : nat =>
      cww b * (kc b) ^ 2 * (Gw b) ^ 2
    + 2 * cwp b * (kc b * ka b) * (Gw b * Gpi b)
    + 2 * cwm b * (kc b) * (Gw b * Gmu b)
    + cpp b * (ka b) ^ 2 * (Gpi b) ^ 2
    + 2 * cpm b * (ka b) * (Gpi b * Gmu b)
    + cmm b * (Gmu b) ^ 2)).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite (eq11_S_GA_grouped_by_order_parameters
               N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
    unfold step05_S_grouped, step05_H_DD, step05_H_Dt, step05_H_tt,
           step05_U_wD, step05_U_wt, step05_U_piD, step05_U_pit,
           step05_U_muD, step05_U_mut, step05_Q_ww, step05_Q_pipi,
           step05_Q_mumu, step05_Q_wpi, step05_Q_wmu, step05_Q_pimu.
    assert (H2 : (2 : R) <> 0) by lra.
    field; repeat split; try lra; try nra; try exact H2;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - apply sumN_ext; intros b Hb; ring.
Qed.
