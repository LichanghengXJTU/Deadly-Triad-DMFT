From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0015_step05_grouped_order_parameters :
  forall
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma
     eps_f S_GA S_kin S_grouped : R)
    (HDD HDt Htt UwD Uwt UpD Upt Qww Qpp Qwp Jw Jp Jm Je : R)
    (kc_m ka_m epsf_m Gw Gpi Geta : R),
    sig_pi2 <> 0 ->
    eps_f = (i_sp - f_sp) + gamma * rho * f_s ->
    S_GA = S_kin + S_grouped ->
    (S_GA - S_grouped = S_kin) /\
    ((eta_f * eps_f) ^ 2 =
       (eta_f ^ 2) *
         ((i_sp - f_sp) ^ 2 +
          2 * gamma * rho * f_s * (i_sp - f_sp) +
          (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
    (((eta_w * kc_v * rho * delta) * (eta_f * eps_f)) =
       (eta_w * eta_f) *
         (kc_v * rho * delta * (i_sp - f_sp) +
          gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
    ((((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) *
        (eta_f * eps_f)) =
       (eta_pi * eta_f / sig_pi2) *
         (ka_v * rho * delta * R_act * (i_sp - f_sp) +
          gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) /\
    (- (1 / 2) *
        (Qww * (Jw ^ 2) + Qpp * (Jp ^ 2) + HDD * (Jm ^ 2) +
         Htt * (Je ^ 2) + 2 * Qwp * Jw * Jp +
         2 * UwD * Jw * Jm + 2 * Uwt * Jw * Je +
         2 * UpD * Jp * Jm + 2 * Upt * Jp * Je +
         2 * HDt * Jm * Je) =
       - (1 / 2) * (HDD * (Jm ^ 2) + 2 * HDt * Jm * Je + Htt * (Je ^ 2)) -
         (UwD * Jw * Jm + Uwt * Jw * Je + UpD * Jp * Jm + Upt * Jp * Je) -
         (1 / 2) * (Qww * (Jw ^ 2) + Qpp * (Jp ^ 2) + 2 * Qwp * Jw * Jp)) /\
    ((kc_m * Gw) ^ 2 + 2 * (kc_m * Gw) * (ka_m * Gpi) +
       (ka_m * Gpi) ^ 2 +
       2 * (kc_m * Gw) * (epsf_m * Geta) +
       2 * (ka_m * Gpi) * (epsf_m * Geta) +
       (epsf_m * Geta) ^ 2 =
       (kc_m ^ 2) * (Gw ^ 2) + 2 * (kc_m * ka_m) * (Gw * Gpi) +
         (ka_m ^ 2) * (Gpi ^ 2) +
         2 * (kc_m * epsf_m) * (Gw * Geta) +
         2 * (ka_m * epsf_m) * (Gpi * Geta) +
         (epsf_m ^ 2) * (Geta ^ 2)).
Proof.
  intros eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma
         eps_f S_GA S_kin S_grouped
         HDD HDt Htt UwD Uwt UpD Upt Qww Qpp Qwp Jw Jp Jm Je
         kc_m ka_m epsf_m Gw Gpi Geta
         Hsig Heps Hsplit.
  pose proof
    (eq38_learned_4sector_coupled_second_moment_expansion
       eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma Hsig)
    as H38.
  rewrite Heps.
  repeat split.
  - lra.
  - ring.
  - ring.
  - field; exact Hsig.
  - field; lra.
  - ring.
Qed.
