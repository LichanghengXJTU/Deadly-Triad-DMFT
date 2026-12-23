From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_param3_of_param4 (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Definition Step05_S_GA_grouped_RHS
  (N M : nat) (KB : KernelBlocks)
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

Theorem v0195_step05_grouped_order_parameters :
  forall (N M B : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param4)
         (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta ract i_sp f_s f_sp gamma38 : R)
         (fa fb fc fd : nat -> R) (kc ka : R),
    sig_pi2 <> 0 ->
    ( S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
        (Step05_param3_of_param4 X) (Step05_param3_of_param4 Xhat) =
      Step05_S_GA_grouped_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
        (Step05_param3_of_param4 X) (Step05_param3_of_param4 Xhat) )
    /\
    ( ( sumN B (fun i : nat =>
           (kc * fa i) * (kc * fb i) +
           2 * (kc * fa i) * (ka * fc i) +
           (ka * fc i) * (ka * fd i)) =
         kc ^ 2 * sumN B (fun i => fa i * fb i) +
         2 * (kc * ka) * sumN B (fun i => fa i * fc i) +
         ka ^ 2 * sumN B (fun i => fc i * fd i) )
      /\
      ( let eps_f := (i_sp - f_sp) + gamma38 * rho * f_s in
        let h_w := eta_w * kc_v * rho * delta in
        let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * ract in
        let h_eta := eta_f * eps_f in
        ( h_eta ^ 2 =
          (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 +
            2 * gamma38 * rho * f_s * (i_sp - f_sp) +
            (gamma38 ^ 2) * (rho ^ 2) * (f_s ^ 2)) ) /\
        ( h_w * h_eta =
          (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) +
            gamma38 * kc_v * (rho ^ 2) * delta * f_s) ) /\
        ( h_pi * h_eta =
          (eta_pi * eta_f / sig_pi2) *
            (ka_v * rho * delta * ract * (i_sp - f_sp) +
             gamma38 * ka_v * (rho ^ 2) * delta * ract * f_s) ) ) ).

Proof.
  intros N M B KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta ract i_sp f_s f_sp gamma38
         fa fb fc fd kc ka Hsig.
  split.
  - unfold Step05_S_GA_grouped_RHS.
    apply eq11_S_GA_grouped_by_order_parameters.
  - split.
    + transitivity
        (sumN B (fun i : nat =>
           kc ^ 2 * (fa i * fb i) +
           2 * (kc * ka) * (fa i * fc i) +
           ka ^ 2 * (fc i * fd i))).
      { apply sumN_ext.
        intros i Hi.
        ring. }
      rewrite sumN_plus, sumN_plus.
      repeat rewrite sumN_scale_l.
      reflexivity.
    + exact (eq38_learned_4sector_coupled_second_moment_expansion
               eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta ract i_sp f_s f_sp gamma38 Hsig).
Qed.
