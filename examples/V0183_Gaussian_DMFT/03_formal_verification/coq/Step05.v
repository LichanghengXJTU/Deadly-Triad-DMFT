From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_ga_grouped (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X)
     - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
     - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
  + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
  + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
       - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
       - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
       - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).

Definition step05_qvec (kc ka etamu Gw Gp epsf : R) : nat -> R :=
  fun j : nat =>
    match j with
    | 0%nat => kc * Gw
    | 1%nat => ka * Gp
    | 2%nat => etamu * (ka * Gp)
    | _ => epsf
    end.

Definition step05_qblocks (kc ka etamu Gw Gp epsf : R) : R :=
  kc ^ 2 * Gw ^ 2
  + 2 * kc * ka * Gw * Gp
  + ka ^ 2 * Gp ^ 2
  + 2 * etamu * ka ^ 2 * Gp ^ 2
  + etamu ^ 2 * ka ^ 2 * Gp ^ 2
  + 2 * kc * etamu * ka * Gw * Gp
  + 2 * kc * Gw * epsf
  + 2 * ka * Gp * epsf
  + 2 * etamu * ka * Gp * epsf
  + epsf ^ 2.

Theorem v0183_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X4 Xhat4 : Param4)
         (kc ka etamu Gw Gp epsf : R)
         (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp : R),
    sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
        (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
        (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)) =
     step05_ga_grouped N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
        (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
        (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) /\
    ((sumN 4 (step05_qvec kc ka etamu Gw Gp epsf)) ^ 2 =
       step05_qblocks kc ka etamu Gw Gp epsf) /\
    (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
     let h_w := eta_w * kc * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
     (h_w * h_eta = (eta_w * eta_f) * (kc * rho * delta * (i_sp - f_sp) + gamma * kc * (rho ^ 2) * delta * f_s)) /\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka * rho * delta * R_act * (i_sp - f_sp) + gamma * ka * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X4 Xhat4
         kc ka etamu Gw Gp epsf eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp Hsig.
  split.
  - unfold step05_ga_grouped.
    exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
             (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
             (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))).
  - split.
    + unfold step05_qvec, step05_qblocks.
      cbn [sumN].
      ring.
    + exact (eq38_learned_4sector_coupled_second_moment_expansion
               eta_w eta_pi eta_f sig_pi2 kc ka rho delta R_act i_sp f_s f_sp gamma Hsig).
Qed.
