From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0173_step05_grouped_order_parameters :
  forall (N M B : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param4)
    (kc ka : R) (Gw Gpi Gmu Feta : Vec)
    (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp : R),
  sig_pi2 <> 0 ->
  (
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
      (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat)) =
    (
      (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p4_w X)
         - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p4_w X) (p4_pi X) (p4_mu X)
         - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p4_pi X) (p4_mu X))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p4_w X) (p4_w Xhat)
           - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p4_w Xhat) (p4_pi X) (p4_mu X)
           - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p4_w X) (p4_pi Xhat)
           - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p4_pi X) (p4_mu X) (p4_pi Xhat)
           - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p4_w X) (p4_mu Xhat)
           - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p4_pi X) (p4_mu X) (p4_mu Xhat))
      + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p4_w Xhat) (p4_w Xhat)
           - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p4_pi Xhat) (p4_pi Xhat)
           - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p4_mu Xhat) (p4_mu Xhat)
           - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_pi Xhat)
           - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_mu Xhat)
           - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p4_pi Xhat) (p4_mu Xhat))
    )
  ) /\
  (
    sumN B (fun b => (kc * Gw b + ka * Gpi b) ^ 2 + Gmu b ^ 2 + Feta b ^ 2) =
    (kc ^ 2) * sumN B (fun b => (Gw b) ^ 2)
    + (2 * kc * ka) * sumN B (fun b => Gw b * Gpi b)
    + (ka ^ 2) * sumN B (fun b => (Gpi b) ^ 2)
    + sumN B (fun b => (Gmu b) ^ 2)
    + sumN B (fun b => (Feta b) ^ 2)
  ) /\
  (
    let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
    let h_w := eta_w * kc * rho * delta in
    let h_pi := (eta_pi / sig_pi2) * ka * rho * delta * R_act in
    let h_eta := eta_f * eps_f in
    (h_eta ^ 2 =
       (eta_f ^ 2) *
       ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp)
          + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
    (h_w * h_eta =
       (eta_w * eta_f) *
       (kc * rho * delta * (i_sp - f_sp)
          + gamma * kc * (rho ^ 2) * delta * f_s)) /\
    (h_pi * h_eta =
       (eta_pi * eta_f / sig_pi2) *
       (ka * rho * delta * R_act * (i_sp - f_sp)
          + gamma * ka * (rho ^ 2) * delta * R_act * f_s))
  ).
Proof.
  intros N M B KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat kc ka Gw Gpi Gmu Feta
         eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
             (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
             (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))).
  - transitivity
      (sumN B (fun b : nat =>
         kc ^ 2 * (Gw b) ^ 2
         + (2 * kc * ka) * (Gw b * Gpi b)
         + ka ^ 2 * (Gpi b) ^ 2
         + (Gmu b) ^ 2
         + (Feta b) ^ 2)).
    + apply sumN_ext; intros b Hb; ring.
    + repeat rewrite sumN_plus.
      repeat rewrite sumN_scale_l.
      ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi eta_f sig_pi2 kc ka rho delta R_act i_sp f_s f_sp gamma Hsig).
Qed.
