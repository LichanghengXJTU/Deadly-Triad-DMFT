From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_eq11_rhs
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

Theorem v0229_step05_grouped_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (Bsz : nat) (K : nat -> nat -> R) (Gw Gp : nat -> R) (kc ka : R)
  (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act
     i_sp f_s f_sp gamma_eta : R)
  (Hsig : sig_pi2 <> 0) :
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     step05_eq11_rhs N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
  /\
  ((sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * (kc * Gw r) * (kc * Gw r'))) =
       kc ^ 2 * sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * Gw r * Gw r')))
   /\
   (sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * (kc * Gw r) * (ka * Gp r'))) =
       (kc * ka) * sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * Gw r * Gp r')))
   /\
   (sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * (ka * Gp r) * (ka * Gp r'))) =
       ka ^ 2 * sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * Gp r * Gp r'))))
  /\
  (let eps_f := (i_sp - f_sp) + gamma_eta * rho * f_s in
   let h_w := eta_w * kc_v * rho * delta in
   let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
   let h_eta := eta_f * eps_f in
   (h_eta ^ 2 =
      (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma_eta * rho * f_s * (i_sp - f_sp)
                     + (gamma_eta ^ 2) * (rho ^ 2) * (f_s ^ 2)))
   /\
   (h_w * h_eta =
      (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp)
                         + gamma_eta * kc_v * (rho ^ 2) * delta * f_s))
   /\
   (h_pi * h_eta =
      (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp)
                                    + gamma_eta * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - unfold step05_eq11_rhs.
    exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R X Xhat).
  - assert (Hinner : forall r : nat,
        sumN Bsz (fun r' => K r r' * (kc * Gw r) * (kc * Gw r')) =
        kc ^ 2 * sumN Bsz (fun r' => K r r' * Gw r * Gw r')).
    { intros r.
      rewrite <- (sumN_scale_l Bsz (kc ^ 2)
                    (fun r' => K r r' * Gw r * Gw r')).
      apply sumN_ext. intros r' Hr'. ring. }
    rewrite (sumN_ext Bsz
      (fun r => sumN Bsz (fun r' => K r r' * (kc * Gw r) * (kc * Gw r')))
      (fun r => kc ^ 2 * sumN Bsz (fun r' => K r r' * Gw r * Gw r'))
      (fun r _ => Hinner r)).
    rewrite sumN_scale_l.
    reflexivity.
  - assert (Hinner : forall r : nat,
        sumN Bsz (fun r' => K r r' * (kc * Gw r) * (ka * Gp r')) =
        (kc * ka) * sumN Bsz (fun r' => K r r' * Gw r * Gp r')).
    { intros r.
      rewrite <- (sumN_scale_l Bsz (kc * ka)
                    (fun r' => K r r' * Gw r * Gp r')).
      apply sumN_ext. intros r' Hr'. ring. }
    rewrite (sumN_ext Bsz
      (fun r => sumN Bsz (fun r' => K r r' * (kc * Gw r) * (ka * Gp r')))
      (fun r => (kc * ka) * sumN Bsz (fun r' => K r r' * Gw r * Gp r'))
      (fun r _ => Hinner r)).
    rewrite sumN_scale_l.
    reflexivity.
  - assert (Hinner : forall r : nat,
        sumN Bsz (fun r' => K r r' * (ka * Gp r) * (ka * Gp r')) =
        ka ^ 2 * sumN Bsz (fun r' => K r r' * Gp r * Gp r')).
    { intros r.
      rewrite <- (sumN_scale_l Bsz (ka ^ 2)
                    (fun r' => K r r' * Gp r * Gp r')).
      apply sumN_ext. intros r' Hr'. ring. }
    rewrite (sumN_ext Bsz
      (fun r => sumN Bsz (fun r' => K r r' * (ka * Gp r) * (ka * Gp r')))
      (fun r => ka ^ 2 * sumN Bsz (fun r' => K r r' * Gp r * Gp r'))
      (fun r _ => Hinner r)).
    rewrite sumN_scale_l.
    reflexivity.
  - apply (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act
             i_sp f_s f_sp gamma_eta).
    exact Hsig.
Qed.
