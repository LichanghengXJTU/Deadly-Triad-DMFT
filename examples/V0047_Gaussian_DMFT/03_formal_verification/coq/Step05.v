From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_S_GA_grouped_rhs
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
   - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
   - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
  + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
     - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
     - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
     - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
     - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
     - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
  + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
     - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
     - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
     - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
     - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
     - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).

Theorem v0047_step05_grouped_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (B : nat) (kc ka Gw Gpi : nat -> R)
  (qww qwp qpp qwm qpm qmm : R) :
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     step05_S_GA_grouped_rhs N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (sumN B (fun b =>
      qww * (kc b * Gw b) * (kc b * Gw b)
      + 2 * qwp * (kc b * Gw b) * (ka b * Gpi b)
      + qpp * (ka b * Gpi b) * (ka b * Gpi b))
   = sumN B (fun b =>
      qww * (kc b ^ 2) * (Gw b ^ 2)
      + 2 * qwp * (kc b * ka b) * (Gw b * Gpi b)
      + qpp * (ka b ^ 2) * (Gpi b ^ 2))) /\
  (sumN B (fun b => sumN B (fun b' =>
      qww * ((kc b * Gw b) * (kc b' * Gw b'))
      + qwp * ((kc b * Gw b) * (ka b' * Gpi b')
             + (ka b * Gpi b) * (kc b' * Gw b'))
      + qpp * ((ka b * Gpi b) * (ka b' * Gpi b'))
      + qwm * 0 + qpm * 0 + qmm * 0))
   = sumN B (fun b => sumN B (fun b' =>
      qww * (kc b * kc b') * (Gw b * Gw b')
      + qwp * (kc b * ka b' * (Gw b * Gpi b')
             + ka b * kc b' * (Gpi b * Gw b'))
      + qpp * (ka b * ka b') * (Gpi b * Gpi b')))).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold step05_S_GA_grouped_rhs.
    exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R X Xhat).
  - apply sumN_ext; intros b Hb.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros b' Hb'.
    ring.
Qed.
