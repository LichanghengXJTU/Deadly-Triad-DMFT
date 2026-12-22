From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_grouped_formula
  (HDD HDtau HtD Htt Qww Qpipi Qmumu Qwpi Qpiw Qwmu Qmuw Qpimu Qmupi
   UwD Uwtau UpiD Upitau UmuD Umutau : R) : R :=
  (1 / 2) *
  (HDD + HDtau + HtD + Htt
   + (Qww + Qpipi + Qmumu + Qwpi + Qpiw + Qwmu + Qmuw + Qpimu + Qmupi)
   - 2 * (UwD + Uwtau + UpiD + Upitau + UmuD + Umutau)).

Definition Step05_grouped_RHS
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  Step05_grouped_formula
    (- (yD ^ 2) * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X))
    (- (yD * ytau) * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X))
    (- (yD * ytau) * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X))
    (- (ytau ^ 2) * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
    (- (cw ^ 2) * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat))
    (- (cpi ^ 2) * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat))
    (- (cmu ^ 2) * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat))
    (- (cw * cpi) * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat))
    (- (cw * cpi) * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat))
    (- (cw * cmu) * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat))
    (- (cw * cmu) * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat))
    (- (cpi * cmu) * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    (- (cpi * cmu) * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    ((cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat))
    ((cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X))
    ((cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat))
    ((cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat))
    ((cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat))
    ((cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)).

Definition Step05_mult_scaling
  (kc ka : R) (Gw Gp : nat -> R) (k : nat) : R :=
  kc ^ 2 * (Gw k * Gw k)
  + (kc * ka) * (Gw k * Gp k)
  + (kc * ka) * (Gp k * Gw k)
  + ka ^ 2 * (Gp k * Gp k).

Theorem v0052_step05_grouped_order_parameters
  (N M B : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (kc ka : R) (Gw Gp : nat -> R) :
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
    = Step05_grouped_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
  /\
  sumN B (fun k => (kc * Gw k + ka * Gp k) * (kc * Gw k + ka * Gp k))
    = sumN B (fun k => Step05_mult_scaling kc ka Gw Gp k).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - rewrite (eq11_S_GA_grouped_by_order_parameters
               N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
    unfold Step05_grouped_RHS, Step05_grouped_formula.
    field; repeat split; try lra; try nra.
  - apply sumN_ext.
    intros k Hk.
    unfold Step05_mult_scaling.
    ring.
Qed.
