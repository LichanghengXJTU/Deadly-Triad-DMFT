From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0013_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R)
    (Fwv Fpiv Fev : nat -> R),
    sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
       (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
       (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)) =
     (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p4_w X4)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p4_w X4) (p4_pi X4) (p4_mu X4)
        - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p4_pi X4) (p4_mu X4))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p4_w X4) (p4_w Xhat4)
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p4_w Xhat4) (p4_pi X4) (p4_mu X4)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p4_w X4) (p4_pi Xhat4)
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p4_pi X4) (p4_mu X4) (p4_pi Xhat4)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p4_w X4) (p4_mu Xhat4)
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p4_pi X4) (p4_mu X4) (p4_mu Xhat4))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p4_w Xhat4) (p4_w Xhat4)
        - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p4_pi Xhat4) (p4_pi Xhat4)
        - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p4_mu Xhat4) (p4_mu Xhat4)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p4_w Xhat4) (p4_pi Xhat4)
        - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p4_w Xhat4) (p4_mu Xhat4)
        - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p4_pi Xhat4) (p4_mu Xhat4)))
    /\
    (sumN N (fun n => (kc_v * Fwv n + ka_v * Fpiv n + Fev n)^2) =
      sumN N (fun n => kc_v^2 * (Fwv n)^2 + ka_v^2 * (Fpiv n)^2 + (Fev n)^2
                      + 2 * kc_v * ka_v * Fwv n * Fpiv n
                      + 2 * kc_v * Fwv n * Fev n
                      + 2 * ka_v * Fpiv n * Fev n))
    /\
    (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2))) /\
     (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s)) /\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X4 Xhat4
         eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp
         Fwv Fpiv Fev Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
      N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
      (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))).
  - apply sumN_ext.
    intros n Hn.
    ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma Hsig).
Qed.
