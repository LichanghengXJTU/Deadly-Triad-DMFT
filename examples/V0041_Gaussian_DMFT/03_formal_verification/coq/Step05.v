From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0041_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (B : nat) (kc_v ka_v f_b g_b : Vec)
         (eta_w eta_pi eta_f sig_pi2 kc_s ka_s rho delta R_act i_sp f_s f_sp gamma38 : R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (sumN B (fun b => (cw * (kc_v b) * (f_b b) + cpi * (ka_v b) * (g_b b)) ^ 2) =
       cw ^ 2 * sumN B (fun b => (kc_v b) ^ 2 * (f_b b) ^ 2)
       + 2 * cw * cpi * sumN B (fun b => (kc_v b) * (ka_v b) * (f_b b * g_b b))
       + cpi ^ 2 * sumN B (fun b => (ka_v b) ^ 2 * (g_b b) ^ 2))
    /\
    (sig_pi2 <> 0 ->
     let eps_f := (i_sp - f_sp) + gamma38 * rho * f_s in
     let h_w := eta_w * kc_s * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_s * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma38 * rho * f_s * (i_sp - f_sp) + (gamma38^2) * (rho^2) * (f_s^2))) /\
     (h_w * h_eta = (eta_w * eta_f) * (kc_s * rho * delta * (i_sp - f_sp) + gamma38 * kc_s * (rho^2) * delta * f_s)) /\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_s * rho * delta * R_act * (i_sp - f_sp) + gamma38 * ka_s * (rho^2) * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat B kc_v ka_v f_b g_b
         eta_w eta_pi eta_f sig_pi2 kc_s ka_s rho delta R_act i_sp f_s f_sp gamma38.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - transitivity
      (sumN B (fun b =>
         cw ^ 2 * ((kc_v b) ^ 2 * (f_b b) ^ 2)
         + 2 * cw * cpi * ((kc_v b) * (ka_v b) * (f_b b * g_b b))
         + cpi ^ 2 * ((ka_v b) ^ 2 * (g_b b) ^ 2))).
    + apply sumN_ext. intros b Hb. ring.
    + repeat rewrite sumN_plus.
      repeat rewrite sumN_scale_l.
      ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion eta_w eta_pi eta_f sig_pi2 kc_s ka_s rho delta R_act i_sp f_s f_sp gamma38).
Qed.
