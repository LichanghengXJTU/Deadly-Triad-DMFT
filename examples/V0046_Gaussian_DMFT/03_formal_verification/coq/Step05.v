From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0046_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (B : nat) (kc_v ka_v : R)
    (Gw Gp eps_seq qww qwp qwe qpp qpe qee : nat -> R)
    (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp : R),
    sig_pi2 <> 0 ->
    (
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
        (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
        (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))
      =
      (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4)))
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4)))
       - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4)))
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))))
      + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))))
    )
    /\
    (
      sumN B (fun b =>
        (kc_v * Gw b) * ((kc_v * Gw b) * qww b + (ka_v * Gp b) * qwp b + eps_seq b * qwe b)
        + (ka_v * Gp b) * ((kc_v * Gw b) * qwp b + (ka_v * Gp b) * qpp b + eps_seq b * qpe b)
        + eps_seq b * ((kc_v * Gw b) * qwe b + (ka_v * Gp b) * qpe b + eps_seq b * qee b))
      =
      sumN B (fun b =>
        (kc_v * kc_v) * (Gw b * Gw b * qww b)
        + (kc_v * ka_v) * (2 * Gw b * Gp b * qwp b)
        + kc_v * (2 * Gw b * eps_seq b * qwe b)
        + (ka_v * ka_v) * (Gp b * Gp b * qpp b)
        + ka_v * (2 * Gp b * eps_seq b * qpe b)
        + eps_seq b * eps_seq b * qee b)
    )
    /\
    (
      (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))^2
      = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2))
    )
    /\
    (
      (eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
      = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s)
    )
    /\
    (
      ((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
      = ((eta_pi * eta_f) / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s)
    ).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X4 Xhat4 B kc_v ka_v Gw Gp eps_seq qww qwp qwe qpp qpe qee
         eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp Hsig.
  assert (Heq38 := eq38_learned_4sector_coupled_second_moment_expansion
                     eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma Hsig).
  destruct Heq38 as [H1 [H2 H3]].
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma
             cpi Fpi cmu Fmu ytau inv_sM w_R
             (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
             (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))).
  - apply sumN_ext. intros b Hb. ring.
  - exact H1.
  - exact H2.
  - exact H3.
Qed.
