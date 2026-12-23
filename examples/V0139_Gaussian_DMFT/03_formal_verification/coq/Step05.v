From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0139_step05_grouped_order_parameters :
  forall (N M B : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM kc ka : R)
    (w_R : Vec) (X Xhat : Param3)
    (Kww Kpp Kwp : nat -> nat -> R) (Gw Gpi : nat -> R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (sumN B (fun b => sumN B (fun bp => Kww b bp * ((kc * Gw b) * (kc * Gw bp)))) =
       (kc * kc) * sumN B (fun b => sumN B (fun bp => Kww b bp * (Gw b * Gw bp))))
    /\
    (sumN B (fun b => sumN B (fun bp => Kwp b bp * ((kc * Gw b) * (ka * Gpi bp)))) =
       (kc * ka) * sumN B (fun b => sumN B (fun bp => Kwp b bp * (Gw b * Gpi bp))))
    /\
    (sumN B (fun b => sumN B (fun bp => Kpp b bp * ((ka * Gpi b) * (ka * Gpi bp)))) =
       (ka * ka) * sumN B (fun b => sumN B (fun bp => Kpp b bp * (Gpi b * Gpi bp)))).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq11_S_GA_grouped_by_order_parameters.
  - transitivity
      (sumN B (fun b =>
         (kc * kc) * sumN B (fun bp => Kww b bp * (Gw b * Gw bp)))).
    + apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros bp Hbp.
      ring.
    + apply sumN_scale_l.
  - transitivity
      (sumN B (fun b =>
         (kc * ka) * sumN B (fun bp => Kwp b bp * (Gw b * Gpi bp)))).
    + apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros bp Hbp.
      ring.
    + apply sumN_scale_l.
  - transitivity
      (sumN B (fun b =>
         (ka * ka) * sumN B (fun bp => Kpp b bp * (Gpi b * Gpi bp)))).
    + apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros bp Hbp.
      ring.
    + apply sumN_scale_l.
Qed.
