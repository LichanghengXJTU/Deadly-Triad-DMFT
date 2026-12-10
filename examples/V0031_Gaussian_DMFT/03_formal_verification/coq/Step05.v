From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0031_step05_grouped_order_parameters :
  forall (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta r_act i_sp f_s f_sp gamma
          hdd hdt htt uwd uwt upd upt d_field t_field j_w j_p gw gp gmu geta icurr : R),
    sig_pi2 <> 0 ->
    ((- (1 / 2) * (hdd * d_field ^ 2 + 2 * hdt * d_field * t_field + htt * t_field ^ 2)
      + icurr * (j_w * (uwd * d_field + uwt * t_field)
                 + j_p * (upd * d_field + upt * t_field))
      - (1 / 2) *
        ((kc_v * gw) ^ 2 + (ka_v * gp) ^ 2 + (0 * gmu) ^ 2 + (eta_f * geta) ^ 2
         + 2 * (kc_v * gw) * (ka_v * gp)
         + 2 * (kc_v * gw) * (0 * gmu)
         + 2 * (kc_v * gw) * (eta_f * geta)
         + 2 * (ka_v * gp) * (0 * gmu)
         + 2 * (ka_v * gp) * (eta_f * geta)
         + 2 * (0 * gmu) * (eta_f * geta)))
     =
     (- (1 / 2) * (hdd * d_field ^ 2 + 2 * hdt * d_field * t_field + htt * t_field ^ 2)
      + icurr * (j_w * (uwd * d_field + uwt * t_field)
                 + j_p * (upd * d_field + upt * t_field))
      - (1 / 2) *
        ((kc_v ^ 2) * gw ^ 2 + 2 * (kc_v * ka_v) * gw * gp
         + 2 * 0 * gw * gmu + 2 * (kc_v * eta_f) * gw * geta
         + (ka_v ^ 2) * gp ^ 2 + 2 * 0 * gp * gmu
         + 2 * (ka_v * eta_f) * gp * geta + 0 * gmu ^ 2
         + 2 * 0 * gmu * geta + (eta_f ^ 2) * geta ^ 2))) /\ 
    (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * r_act in
     let h_eta := eta_f * eps_f in
     (h_eta ^ 2 =
        eta_f ^ 2 *
          ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp)
           + gamma ^ 2 * rho ^ 2 * f_s ^ 2)) /\ 
     (h_w * h_eta =
        (eta_w * eta_f) *
          (kc_v * rho * delta * (i_sp - f_sp)
           + gamma * kc_v * rho ^ 2 * delta * f_s)) /\ 
     (h_pi * h_eta =
        (eta_pi * eta_f / sig_pi2) *
          (ka_v * rho * delta * r_act * (i_sp - f_sp)
           + gamma * ka_v * rho ^ 2 * delta * r_act * f_s))).
Proof.
  intros eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta r_act i_sp f_s f_sp gamma
         hdd hdt htt uwd uwt upd upt d_field t_field j_w j_p gw gp gmu geta icurr Hsig.
  split.
  - field; lra.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
             eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta r_act i_sp f_s f_sp gamma Hsig).
Qed.
