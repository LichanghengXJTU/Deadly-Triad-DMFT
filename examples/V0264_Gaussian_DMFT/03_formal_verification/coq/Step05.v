From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_param3_of_param4 (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Theorem v0264_step05_grouped_order_parameters :
  forall
    (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R)
    (n : nat) (Kb : nat -> nat -> R) (Gw Gpi Get : nat -> R),
  ( S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (Step05_param3_of_param4 X4)
      (Step05_param3_of_param4 Xhat4) =
      (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R
            (p_w (Step05_param3_of_param4 X4))
         - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
            (p_w (Step05_param3_of_param4 X4))
            (p_pi (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 X4))
         - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2)
            (p_pi (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 X4)))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R
            (p_w (Step05_param3_of_param4 X4))
            (p_w (Step05_param3_of_param4 Xhat4))
         - (cw * Fw) * ytau * r_wtau N M KB inv_sM
            (p_w (Step05_param3_of_param4 Xhat4))
            (p_pi (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 X4))
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R
            (p_w (Step05_param3_of_param4 X4))
            (p_pi (Step05_param3_of_param4 Xhat4))
         - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
            (p_pi (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 X4))
            (p_pi (Step05_param3_of_param4 Xhat4))
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R
            (p_w (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 Xhat4))
         - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
            (p_pi (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 X4))
            (p_mu (Step05_param3_of_param4 Xhat4)))
      + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB)
            (p_w (Step05_param3_of_param4 Xhat4))
            (p_w (Step05_param3_of_param4 Xhat4))
         - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB)
            (p_pi (Step05_param3_of_param4 Xhat4))
            (p_pi (Step05_param3_of_param4 Xhat4))
         - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB)
            (p_mu (Step05_param3_of_param4 Xhat4))
            (p_mu (Step05_param3_of_param4 Xhat4))
         - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
            (p_w (Step05_param3_of_param4 Xhat4))
            (p_pi (Step05_param3_of_param4 Xhat4))
         - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
            (p_w (Step05_param3_of_param4 Xhat4))
            (p_mu (Step05_param3_of_param4 Xhat4))
         - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
            (p_pi (Step05_param3_of_param4 Xhat4))
            (p_mu (Step05_param3_of_param4 Xhat4))) )
  /\
  ( sumN n (fun i => sumN n (fun j =>
        Kb i j * ((kc_v * Gw i) * (kc_v * Gw j)
                + 2 * (kc_v * Gw i) * (ka_v * Gpi j)
                + (ka_v * Gpi i) * (ka_v * Gpi j)
                + 2 * (kc_v * Gw i) * Get j
                + 2 * (ka_v * Gpi i) * Get j
                + Get i * Get j))) =
    sumN n (fun i => sumN n (fun j =>
        Kb i j * (kc_v ^ 2 * (Gw i * Gw j)
                + 2 * (kc_v * ka_v) * (Gw i * Gpi j)
                + ka_v ^ 2 * (Gpi i * Gpi j)
                + 2 * kc_v * (Gw i * Get j)
                + 2 * ka_v * (Gpi i * Get j)
                + Get i * Get j))) )
  /\
  ( sig_pi2 <> 0 ->
      let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
      let h_w := eta_w * kc_v * rho * delta in
      let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
      let h_eta := eta_f * eps_f in
      (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2
                    + 2 * gamma * rho * f_s * (i_sp - f_sp)
                    + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
      (h_w * h_eta = (eta_w * eta_f) *
                    (kc_v * rho * delta * (i_sp - f_sp)
                     + gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
      (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) *
                    (ka_v * rho * delta * R_act * (i_sp - f_sp)
                     + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) ).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X4 Xhat4
         eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp
         n Kb Gw Gpi Get.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R
             (Step05_param3_of_param4 X4)
             (Step05_param3_of_param4 Xhat4)).
  - apply sumN_ext; intros i Hi.
    apply sumN_ext; intros j Hj.
    ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma).
Qed.
