From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0149_step05_grouped_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (Nb : nat)
  (Qww_b Qwp_b Qpp_b Qwmu_b Qpmu_b Qmumu_b Gw_b Gpi_b Gmu_b : nat -> R)
  (kc ka : R) :
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (sumN Nb (fun b : nat =>
      (1 / 2) * Qww_b b * (kc * Gw_b b)^2
      + Qwp_b b * (kc * Gw_b b) * (ka * Gpi_b b)
      + (1 / 2) * Qpp_b b * (ka * Gpi_b b)^2
      + Qwmu_b b * (kc * Gw_b b) * Gmu_b b
      + Qpmu_b b * (ka * Gpi_b b) * Gmu_b b
      + (1 / 2) * Qmumu_b b * (Gmu_b b)^2) =
   sumN Nb (fun b : nat =>
      (1 / 2) * kc^2 * Qww_b b * (Gw_b b)^2
      + kc * ka * Qwp_b b * (Gw_b b) * (Gpi_b b)
      + (1 / 2) * ka^2 * Qpp_b b * (Gpi_b b)^2
      + kc * Qwmu_b b * (Gw_b b) * Gmu_b b
      + ka * Qpmu_b b * (Gpi_b b) * Gmu_b b
      + (1 / 2) * Qmumu_b b * (Gmu_b b)^2)).
Proof.
  split.
  - apply eq11_S_GA_grouped_by_order_parameters.
  - apply sumN_ext.
    intros b Hb.
    field; repeat split; try lra; try nra.
Qed.
