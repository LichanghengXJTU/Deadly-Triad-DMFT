From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_to3 (P : Param4) : Param3 :=
  mkParam3 (p4_w P) (p4_pi P) (p4_mu P).

Theorem v0080_step05_grouped_order_parameters
  (N M Bsz : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (Y Yhat : Param4)
  (kc_v ka_v : nat -> R) (Gw Gpi Geta : nat -> R)
  (eta_w eta_pi eta_f sig_pi2 kc0 ka0 rho delta R_act i_sp f_s f_sp gamma_e : R)
  (H_sig : sig_pi2 <> 0) :
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
     (Step05_to3 Y) (Step05_to3 Yhat) =
   (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w (Step05_to3 Y)) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w (Step05_to3 Y)) (p_pi (Step05_to3 Y)) (p_mu (Step05_to3 Y)) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi (Step05_to3 Y)) (p_mu (Step05_to3 Y)))
   + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w (Step05_to3 Y)) (p_w (Step05_to3 Yhat)) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w (Step05_to3 Yhat)) (p_pi (Step05_to3 Y)) (p_mu (Step05_to3 Y))
      - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w (Step05_to3 Y)) (p_pi (Step05_to3 Yhat)) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi (Step05_to3 Y)) (p_mu (Step05_to3 Y)) (p_pi (Step05_to3 Yhat))
      - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w (Step05_to3 Y)) (p_mu (Step05_to3 Yhat)) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi (Step05_to3 Y)) (p_mu (Step05_to3 Y)) (p_mu (Step05_to3 Yhat)))
   + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w (Step05_to3 Yhat)) (p_w (Step05_to3 Yhat)) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi (Step05_to3 Yhat)) (p_pi (Step05_to3 Yhat)) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu (Step05_to3 Yhat)) (p_mu (Step05_to3 Yhat))
      - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w (Step05_to3 Yhat)) (p_pi (Step05_to3 Yhat)) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w (Step05_to3 Yhat)) (p_mu (Step05_to3 Yhat)) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi (Step05_to3 Yhat)) (p_mu (Step05_to3 Yhat))))
  /\
  (sumN Bsz (fun b =>
       (kc_v b * Gw b)^2 + 2 * (kc_v b * Gw b) * (ka_v b * Gpi b) +
       (ka_v b * Gpi b)^2 + (Geta b)^2) =
   sumN Bsz (fun b =>
       (kc_v b)^2 * (Gw b)^2 + 2 * (kc_v b * ka_v b) * ((Gw b) * (Gpi b)) +
       (ka_v b)^2 * (Gpi b)^2 + (Geta b)^2))
  /\
  ((eta_f * ((i_sp - f_sp) + gamma_e * rho * f_s))^2 =
   (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma_e * rho * f_s * (i_sp - f_sp) + (gamma_e^2) * (rho^2) * (f_s^2)))
  /\
  (((eta_w * kc0 * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma_e * rho * f_s))) =
   (eta_w * eta_f) * (kc0 * rho * delta * (i_sp - f_sp) + gamma_e * kc0 * (rho^2) * delta * f_s))
  /\
  ((((eta_pi / sig_pi2) * ka0 * rho * delta * R_act) *
      (eta_f * ((i_sp - f_sp) + gamma_e * rho * f_s))) =
   (eta_pi * eta_f / sig_pi2) *
      (ka0 * rho * delta * R_act * (i_sp - f_sp) +
       gamma_e * ka0 * (rho^2) * delta * R_act * f_s)).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply eq11_S_GA_grouped_by_order_parameters.
  - apply sumN_ext.
    intros b Hb.
    ring.
  - destruct (eq38_learned_4sector_coupled_second_moment_expansion
        eta_w eta_pi eta_f sig_pi2 kc0 ka0 rho delta R_act i_sp f_s f_sp gamma_e H_sig)
      as [Heta [Hw Hpi]].
    exact Heta.
  - destruct (eq38_learned_4sector_coupled_second_moment_expansion
        eta_w eta_pi eta_f sig_pi2 kc0 ka0 rho delta R_act i_sp f_s f_sp gamma_e H_sig)
      as [Heta [Hw Hpi]].
    exact Hw.
  - destruct (eq38_learned_4sector_coupled_second_moment_expansion
        eta_w eta_pi eta_f sig_pi2 kc0 ka0 rho delta R_act i_sp f_s f_sp gamma_e H_sig)
      as [Heta [Hw Hpi]].
    exact Hpi.
Qed.
