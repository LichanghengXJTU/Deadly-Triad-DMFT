From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_proj3 (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Theorem v0163_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma_ga cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 X4hat : Param4)
    (kc_v ka_v rho delta eta_w eta_pi eta_f sig_pi2 R_act i_sp f_s f_sp gamma38 : R)
    (B : nat) (Fw_b Fpi_b : nat -> R),
  sig_pi2 <> 0 ->
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma_ga cpi Fpi cmu Fmu ytau inv_sM w_R
     (Step05_proj3 X4) (Step05_proj3 X4hat) =
     (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma_ga w_R (p_w (Step05_proj3 X4)) -
        yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma_ga w_R (p_w (Step05_proj3 X4)) (p_pi (Step05_proj3 X4)) (p_mu (Step05_proj3 X4)) -
        (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi (Step05_proj3 X4)) (p_mu (Step05_proj3 X4)))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma_ga w_R (p_w (Step05_proj3 X4)) (p_w (Step05_proj3 X4hat)) -
          (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w (Step05_proj3 X4hat)) (p_pi (Step05_proj3 X4)) (p_mu (Step05_proj3 X4))
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma_ga w_R (p_w (Step05_proj3 X4)) (p_pi (Step05_proj3 X4hat)) -
          (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi (Step05_proj3 X4)) (p_mu (Step05_proj3 X4)) (p_pi (Step05_proj3 X4hat))
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma_ga w_R (p_w (Step05_proj3 X4)) (p_mu (Step05_proj3 X4hat)) -
          (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi (Step05_proj3 X4)) (p_mu (Step05_proj3 X4)) (p_mu (Step05_proj3 X4hat)))
     + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w (Step05_proj3 X4hat)) (p_w (Step05_proj3 X4hat)) -
          (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi (Step05_proj3 X4hat)) (p_pi (Step05_proj3 X4hat)) -
          (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu (Step05_proj3 X4hat)) (p_mu (Step05_proj3 X4hat))
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w (Step05_proj3 X4hat)) (p_pi (Step05_proj3 X4hat)) -
          cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w (Step05_proj3 X4hat)) (p_mu (Step05_proj3 X4hat)) -
          cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi (Step05_proj3 X4hat)) (p_mu (Step05_proj3 X4hat))))
  /\
  (sumN B (fun b : nat =>
      (kc_v * Fw_b b) * (kc_v * Fw_b b)
      + 2 * ((kc_v * Fw_b b) * (ka_v * Fpi_b b))
      + (ka_v * Fpi_b b) * (ka_v * Fpi_b b)) =
     kc_v ^ 2 * sumN B (fun b : nat => Fw_b b * Fw_b b)
     + 2 * (kc_v * ka_v) * sumN B (fun b : nat => Fw_b b * Fpi_b b)
     + ka_v ^ 2 * sumN B (fun b : nat => Fpi_b b * Fpi_b b))
  /\
  (((eta_f * ((i_sp - f_sp) + gamma38 * rho * f_s)) ^ 2 =
      (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma38 * rho * f_s * (i_sp - f_sp) + (gamma38 ^ 2) * (rho ^ 2) * (f_s ^ 2)))
   /\
   ((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma38 * rho * f_s)) =
      (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma38 * kc_v * (rho ^ 2) * delta * f_s))
   /\
   (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma38 * rho * f_s)) =
      (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma38 * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma_ga cpi Fpi cmu Fmu ytau inv_sM w_R X4 X4hat
         kc_v ka_v rho delta eta_w eta_pi eta_f sig_pi2 R_act i_sp f_s f_sp gamma38 B Fw_b Fpi_b Hsig.
  assert (H38 := eq38_learned_4sector_coupled_second_moment_expansion
                  eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma38 Hsig).
  cbv zeta in H38.
  destruct H38 as [H38a [H38b H38c]].
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma_ga cpi Fpi cmu Fmu ytau inv_sM w_R
             (Step05_proj3 X4) (Step05_proj3 X4hat)).
  - assert (Hpoint : forall b : nat,
        (kc_v * Fw_b b) * (kc_v * Fw_b b)
        + 2 * ((kc_v * Fw_b b) * (ka_v * Fpi_b b))
        + (ka_v * Fpi_b b) * (ka_v * Fpi_b b) =
        kc_v ^ 2 * (Fw_b b * Fw_b b)
        + (2 * (kc_v * ka_v)) * (Fw_b b * Fpi_b b)
        + ka_v ^ 2 * (Fpi_b b * Fpi_b b)).
    { intro b. ring. }
    assert (Hext :
      sumN B (fun b : nat =>
        (kc_v * Fw_b b) * (kc_v * Fw_b b)
        + 2 * ((kc_v * Fw_b b) * (ka_v * Fpi_b b))
        + (ka_v * Fpi_b b) * (ka_v * Fpi_b b)) =
      sumN B (fun b : nat =>
        kc_v ^ 2 * (Fw_b b * Fw_b b)
        + (2 * (kc_v * ka_v)) * (Fw_b b * Fpi_b b)
        + ka_v ^ 2 * (Fpi_b b * Fpi_b b))).
    { apply sumN_ext. intros b Hb. apply Hpoint. }
    rewrite Hext.
    repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    ring.
  - exact H38a.
  - exact H38b.
  - exact H38c.
Qed.
