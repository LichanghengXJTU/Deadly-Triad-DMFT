From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step05_sumN_double_scale_sq :
  forall (B : nat) (K : nat -> nat -> R) (G : nat -> R) (c : R),
    sumN B (fun b => sumN B (fun d => K b d * ((c * G b) * (c * G d)))) =
    c ^ 2 * sumN B (fun b => sumN B (fun d => K b d * (G b * G d))).
Proof.
  intros B K G c.
  transitivity (sumN B (fun b => (c * c) * sumN B (fun d => K b d * (G b * G d)))).
  - apply sumN_ext.
    intros b Hb.
    transitivity (sumN B (fun d => (c * c) * (K b d * (G b * G d)))).
    + apply sumN_ext.
      intros d Hd.
      ring.
    + apply sumN_scale_l.
  - rewrite sumN_scale_l.
    replace (c * c) with (c ^ 2) by ring.
    reflexivity.
Qed.

Lemma step05_sumN_double_scale_cross :
  forall (B : nat) (K : nat -> nat -> R) (G1 G2 : nat -> R) (c1 c2 : R),
    sumN B (fun b => sumN B (fun d => K b d * ((c1 * G1 b) * (c2 * G2 d)))) =
    (c1 * c2) * sumN B (fun b => sumN B (fun d => K b d * (G1 b * G2 d))).
Proof.
  intros B K G1 G2 c1 c2.
  transitivity (sumN B (fun b => (c1 * c2) * sumN B (fun d => K b d * (G1 b * G2 d)))).
  - apply sumN_ext.
    intros b Hb.
    transitivity (sumN B (fun d => (c1 * c2) * (K b d * (G1 b * G2 d)))).
    + apply sumN_ext.
      intros d Hd.
      ring.
    + apply sumN_scale_l.
  - rewrite sumN_scale_l.
    reflexivity.
Qed.

Theorem v0079_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (Bsz : nat) (KQ : nat -> nat -> R) (kc_q ka_q : R) (Gw Gpi : nat -> R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R),
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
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
         - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p4_pi Xhat4) (p4_mu Xhat4)) /\
    sumN Bsz (fun b => sumN Bsz (fun c => KQ b c * ((kc_q * Gw b) * (kc_q * Gw c)))) =
      kc_q ^ 2 * sumN Bsz (fun b => sumN Bsz (fun c => KQ b c * (Gw b * Gw c))) /\
    sumN Bsz (fun b => sumN Bsz (fun c => KQ b c * ((kc_q * Gw b) * (ka_q * Gpi c)))) =
      (kc_q * ka_q) * sumN Bsz (fun b => sumN Bsz (fun c => KQ b c * (Gw b * Gpi c))) /\
    sumN Bsz (fun b => sumN Bsz (fun c => KQ b c * ((ka_q * Gpi b) * (ka_q * Gpi c)))) =
      ka_q ^ 2 * sumN Bsz (fun b => sumN Bsz (fun c => KQ b c * (Gpi b * Gpi c))) /\
    (sig_pi2 <> 0 ->
      let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
      let h_w := eta_w * kc_v * rho * delta in
      let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
      let h_eta := eta_f * eps_f in
      (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
      (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
      (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
      (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))).
  - apply step05_sumN_double_scale_sq.
  - apply step05_sumN_double_scale_cross.
  - apply step05_sumN_double_scale_sq.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma).
Qed.
