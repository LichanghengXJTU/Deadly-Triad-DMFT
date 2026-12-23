From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0212_step05_grouped_order_parameters :
  forall (NN MM nB : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma38 : R)
         (kc ka : R) (Gw Gpi epsf : nat -> R),
    sig_pi2 <> 0 ->
    S_GA_expanded_RHS NN MM KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (- (1 / 2) * yD ^ 2 * h_DD NN KB (inv_sN ^ 2) gamma w_R (p_w X)
       - yD * ytau * h_Dtau NN MM KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
       - (1 / 2) * ytau ^ 2 * h_tautau MM KB (inv_sM ^ 2) (p_pi X) (p_mu X))
      + (- (cw * Fw) * yD * r_wD NN KB inv_sN gamma w_R (p_w X) (p_w Xhat)
         - (cw * Fw) * ytau * r_wtau NN MM KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
         - (cpi * Fpi) * yD * r_piD NN MM KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
         - (cpi * Fpi) * ytau * r_pitau MM KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
         - (cmu * Fmu) * yD * r_muD NN MM KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
         - (cmu * Fmu) * ytau * r_mutau MM KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin NN NN (mat_pp KB) (p_w Xhat) (p_w Xhat)
         - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin MM MM (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin MM MM (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         - cw * cpi * (Fw * Fpi) * blin NN MM (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         - cw * cmu * (Fw * Fmu) * blin NN MM (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         - cpi * cmu * (Fpi * Fmu) * blin MM MM (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    /\ sumN nB (fun b => (kc * Gw b + ka * Gpi b + epsf b) ^ 2) =
       sumN nB (fun b => kc ^ 2 * (Gw b) ^ 2 + ka ^ 2 * (Gpi b) ^ 2 + (epsf b) ^ 2
                      + 2 * kc * ka * Gw b * Gpi b
                      + 2 * kc * Gw b * epsf b
                      + 2 * ka * Gpi b * epsf b)
    /\ (let eps_f := (i_sp - f_sp) + gamma38 * rho * f_s in
        let h_w := eta_w * kc_v * rho * delta in
        let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
        let h_eta := eta_f * eps_f in
        (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma38 * rho * f_s * (i_sp - f_sp) + (gamma38 ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
        (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma38 * kc_v * (rho ^ 2) * delta * f_s)) /\
        (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma38 * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros NN MM nB KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma38 kc ka Gw Gpi epsf Hsig.
  split.
  - exact (eq11_S_GA_grouped_by_order_parameters NN MM KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - split.
    + apply sumN_ext; intros b Hb; ring.
    + exact (eq38_learned_4sector_coupled_second_moment_expansion eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma38 Hsig).
Qed.
