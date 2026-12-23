From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0199_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (B : nat) (kc ka : R) (Gw Gp : nat -> R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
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
          - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
    (sumN B (fun b : nat =>
        (kc * Gw b) * (kc * Gw b)
        + 2 * (kc * Gw b) * (ka * Gp b)
        + (ka * Gp b) * (ka * Gp b)) =
       kc ^ 2 * sumN B (fun b : nat => Gw b * Gw b)
       + 2 * (kc * ka) * sumN B (fun b : nat => Gw b * Gp b)
       + ka ^ 2 * sumN B (fun b : nat => Gp b * Gp b)).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq11_S_GA_grouped_by_order_parameters.
  - assert (Hww :
        sumN B (fun b : nat => (kc * Gw b) * (kc * Gw b)) =
        kc ^ 2 * sumN B (fun b : nat => Gw b * Gw b)).
    { rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros b Hb.
      ring. }
    assert (Hcross :
        sumN B (fun b : nat => 2 * (kc * Gw b) * (ka * Gp b)) =
        2 * (kc * ka) * sumN B (fun b : nat => Gw b * Gp b)).
    { rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros b Hb.
      ring. }
    assert (Hpp :
        sumN B (fun b : nat => (ka * Gp b) * (ka * Gp b)) =
        ka ^ 2 * sumN B (fun b : nat => Gp b * Gp b)).
    { rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros b Hb.
      ring. }
    assert (Hsplit :
        sumN B (fun b : nat =>
          (kc * Gw b) * (kc * Gw b)
          + 2 * (kc * Gw b) * (ka * Gp b)
          + (ka * Gp b) * (ka * Gp b)) =
        sumN B (fun b : nat => (kc * Gw b) * (kc * Gw b))
        + sumN B (fun b : nat => 2 * (kc * Gw b) * (ka * Gp b))
        + sumN B (fun b : nat => (ka * Gp b) * (ka * Gp b))).
    { rewrite sumN_plus.
      rewrite sumN_plus.
      ring. }
    rewrite Hsplit.
    rewrite Hww.
    rewrite Hcross.
    rewrite Hpp.
    reflexivity.
Qed.
