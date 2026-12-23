From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0140_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X4 X4hat : Param4)
         (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R)
         (B : nat) (kc_b ka_b Gw_b Gp_b F_eta_b : nat -> R),
    sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
       (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
       (mkParam3 (p4_w X4hat) (p4_pi X4hat) (p4_mu X4hat))
     = (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p4_w X4)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
            (p4_w X4) (p4_pi X4) (p4_mu X4)
        - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p4_pi X4) (p4_mu X4))
       + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p4_w X4) (p4_w X4hat)
          - (cw * Fw) * ytau * r_wtau N M KB inv_sM
              (p4_w X4hat) (p4_pi X4) (p4_mu X4)
          - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R
              (p4_w X4) (p4_pi X4hat)
          - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
              (p4_pi X4) (p4_mu X4) (p4_pi X4hat)
          - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R
              (p4_w X4) (p4_mu X4hat)
          - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
              (p4_pi X4) (p4_mu X4) (p4_mu X4hat))
       + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB)
              (p4_w X4hat) (p4_w X4hat)
          - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB)
              (p4_pi X4hat) (p4_pi X4hat)
          - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB)
              (p4_mu X4hat) (p4_mu X4hat)
          - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
              (p4_w X4hat) (p4_pi X4hat)
          - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
              (p4_w X4hat) (p4_mu X4hat)
          - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
              (p4_pi X4hat) (p4_mu X4hat)))
    /\
    (sumN B (fun b =>
       (kc_b b * Gw_b b + ka_b b * Gp_b b)^2 + F_eta_b b^2)
     = sumN B (fun b =>
       kc_b b^2 * (Gw_b b)^2
       + 2 * (kc_b b * ka_b b) * (Gw_b b * Gp_b b)
       + (ka_b b)^2 * (Gp_b b)^2
       + (F_eta_b b)^2))
    /\
    (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2
                            + 2 * gamma * rho * f_s * (i_sp - f_sp)
                            + (gamma^2) * (rho^2) * (f_s^2))) /\
     (h_w * h_eta = (eta_w * eta_f) *
        (kc_v * rho * delta * (i_sp - f_sp)
         + gamma * kc_v * (rho^2) * delta * f_s)) /\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) *
        (ka_v * rho * delta * R_act * (i_sp - f_sp)
         + gamma * ka_v * (rho^2) * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X4 X4hat eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta
         R_act i_sp f_s f_sp B kc_b ka_b Gw_b Gp_b F_eta_b Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma
             cpi Fpi cmu Fmu ytau inv_sM w_R
             (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
             (mkParam3 (p4_w X4hat) (p4_pi X4hat) (p4_mu X4hat))).
  - apply sumN_ext. intros b Hb. ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act
             i_sp f_s f_sp gamma Hsig).
Qed.
