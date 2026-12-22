From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_to3 (P : Param4) : Param3 :=
  mkParam3 (p4_w P) (p4_pi P) (p4_mu P).

Theorem v0064_step05_grouped_order_parameters :
  forall (N M B : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param4)
         (kc_v ka_v : R) (gw gp fe : nat -> R)
         (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp : R),
    sig_pi2 <> 0 ->
      (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu
         ytau inv_sM w_R (step05_to3 X) (step05_to3 Xhat) =
       (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R
            (p_w (step05_to3 X))
          - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
              (p_w (step05_to3 X)) (p_pi (step05_to3 X)) (p_mu (step05_to3 X))
          - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2)
              (p_pi (step05_to3 X)) (p_mu (step05_to3 X)))
       + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R
              (p_w (step05_to3 X)) (p_w (step05_to3 Xhat))
            - (cw * Fw) * ytau * r_wtau N M KB inv_sM
              (p_w (step05_to3 Xhat)) (p_pi (step05_to3 X)) (p_mu (step05_to3 X))
            - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R
              (p_w (step05_to3 X)) (p_pi (step05_to3 Xhat))
            - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
              (p_pi (step05_to3 X)) (p_mu (step05_to3 X)) (p_pi (step05_to3 Xhat))
            - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R
              (p_w (step05_to3 X)) (p_mu (step05_to3 Xhat))
            - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
              (p_pi (step05_to3 X)) (p_mu (step05_to3 X)) (p_mu (step05_to3 Xhat)))
       + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB)
              (p_w (step05_to3 Xhat)) (p_w (step05_to3 Xhat))
            - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB)
              (p_pi (step05_to3 Xhat)) (p_pi (step05_to3 Xhat))
            - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB)
              (p_mu (step05_to3 Xhat)) (p_mu (step05_to3 Xhat))
            - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
              (p_w (step05_to3 Xhat)) (p_pi (step05_to3 Xhat))
            - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
              (p_w (step05_to3 Xhat)) (p_mu (step05_to3 Xhat))
            - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
              (p_pi (step05_to3 Xhat)) (p_mu (step05_to3 Xhat))))
      /\
      (sumN B (fun c => (kc_v * gw c + ka_v * gp c + fe c) ^ 2) =
         kc_v ^ 2 * sumN B (fun c => (gw c) ^ 2)
         + 2 * kc_v * ka_v * sumN B (fun c => gw c * gp c)
         + ka_v ^ 2 * sumN B (fun c => (gp c) ^ 2)
         + 2 * kc_v * sumN B (fun c => gw c * fe c)
         + 2 * ka_v * sumN B (fun c => gp c * fe c)
         + sumN B (fun c => (fe c) ^ 2))
      /\
      (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
       let h_w := eta_w * kc_v * rho * delta in
       let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
       let h_eta := eta_f * eps_f in
       (h_eta ^ 2 =
          (eta_f ^ 2) * ((i_sp - f_sp) ^ 2
            + 2 * gamma * rho * f_s * (i_sp - f_sp)
            + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
       (h_w * h_eta =
          (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp)
            + gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
       (h_pi * h_eta =
          (eta_pi * eta_f / sig_pi2) *
            (ka_v * rho * delta * R_act * (i_sp - f_sp)
             + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros N M B KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat kc_v ka_v gw gp fe
         eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R (step05_to3 X) (step05_to3 Xhat)).
  - transitivity
      (sumN B (fun c =>
         kc_v ^ 2 * (gw c) ^ 2
         + (2 * kc_v * ka_v) * (gw c * gp c)
         + ka_v ^ 2 * (gp c) ^ 2
         + (2 * kc_v) * (gw c * fe c)
         + (2 * ka_v) * (gp c * fe c)
         + (fe c) ^ 2)).
    { apply sumN_ext. intros c Hc. ring. }
    rewrite <- (sumN_scale_l B (kc_v ^ 2) (fun c => (gw c) ^ 2)).
    rewrite <- (sumN_scale_l B (2 * kc_v * ka_v) (fun c => gw c * gp c)).
    rewrite <- (sumN_scale_l B (ka_v ^ 2) (fun c => (gp c) ^ 2)).
    rewrite <- (sumN_scale_l B (2 * kc_v) (fun c => gw c * fe c)).
    rewrite <- (sumN_scale_l B (2 * ka_v) (fun c => gp c * fe c)).
    repeat rewrite <- sumN_plus.
    apply sumN_ext. intros c Hc. ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act
             i_sp f_s f_sp gamma Hsig).
Qed.
