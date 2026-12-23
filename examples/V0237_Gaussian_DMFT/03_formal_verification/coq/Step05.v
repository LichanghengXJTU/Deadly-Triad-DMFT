From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_toParam3 (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Definition Step05_grouped_RHS
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
     - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
     - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
  + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
  + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
       - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
       - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
       - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).

Theorem v0237_step05_grouped_order_parameters :
  forall (N_particles M_particles : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (B : nat) (kc ka : R) (Gw Gpi : nat -> R)
    (eta_w eta_pi sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma_eta : R),
  sig_pi2 <> 0 ->
  (S_GA_expanded_RHS N_particles M_particles KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
       (Step05_toParam3 X4) (Step05_toParam3 Xhat4)
     = Step05_grouped_RHS N_particles M_particles KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
         (Step05_toParam3 X4) (Step05_toParam3 Xhat4))
  /\
  (sumN B (fun q => (kc * Gw q + ka * Gpi q) ^ 2)
     = kc^2 * sumN B (fun q => Gw q * Gw q)
       + 2 * (kc * ka) * sumN B (fun q => Gw q * Gpi q)
       + ka^2 * sumN B (fun q => Gpi q * Gpi q))
  /\
  (let eps_f := (i_sp - f_sp) + gamma_eta * rho * f_s in
   let h_w := eta_w * kc_v * rho * delta in
   let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
   let h_eta := (p4_aux X4 0%nat) * eps_f in
   (h_eta ^ 2 =
      ((p4_aux X4 0%nat) ^ 2) *
      ((i_sp - f_sp) ^ 2 + 2 * gamma_eta * rho * f_s * (i_sp - f_sp) +
        (gamma_eta ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
   (h_w * h_eta =
      (eta_w * (p4_aux X4 0%nat)) *
      (kc_v * rho * delta * (i_sp - f_sp) +
        gamma_eta * kc_v * (rho ^ 2) * delta * f_s)) /\
   (h_pi * h_eta =
      (eta_pi * (p4_aux X4 0%nat) / sig_pi2) *
      (ka_v * rho * delta * R_act * (i_sp - f_sp) +
        gamma_eta * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros N_particles M_particles KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X4 Xhat4 B kc ka Gw Gpi eta_w eta_pi sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma_eta Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold Step05_grouped_RHS.
    exact (eq11_S_GA_grouped_by_order_parameters N_particles M_particles KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R (Step05_toParam3 X4) (Step05_toParam3 Xhat4)).
  - apply eq_trans with
        (y := sumN B (fun q => kc ^ 2 * (Gw q * Gw q) + (2 * (kc * ka)) * (Gw q * Gpi q) + ka ^ 2 * (Gpi q * Gpi q))).
    + apply sumN_ext. intros q Hq. ring.
    + rewrite sumN_plus. rewrite sumN_plus. rewrite !sumN_scale_l. ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi (p4_aux X4 0%nat) sig_pi2 kc_v ka_v rho delta
             R_act i_sp f_s f_sp gamma_eta Hsig).
Qed.
