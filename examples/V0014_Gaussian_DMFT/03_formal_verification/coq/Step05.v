From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0014_step05_grouped_order_parameters :
  forall (d1 d2 t1 t2 gw1 gw2 gp1 gp2 ge1 ge2 yw yp Wvar Pvar Evar
          eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R),
  sig_pi2 <> 0 ->
  (
    (- (1 / 2)) *
      ((yw * d1 + yp * t1 + gw1 * Wvar + gp1 * Pvar + ge1 * Evar) ^ 2 +
       (yw * d2 + yp * t2 + gw2 * Wvar + gp2 * Pvar + ge2 * Evar) ^ 2)
    =
    (- (1 / 2)) *
      ((d1 ^ 2 + d2 ^ 2) * yw ^ 2
       + 2 * (d1 * t1 + d2 * t2) * yw * yp
       + (t1 ^ 2 + t2 ^ 2) * yp ^ 2
       + 2 * (d1 * gw1 + d2 * gw2) * yw * Wvar
       + 2 * (d1 * gp1 + d2 * gp2) * yw * Pvar
       + 2 * (d1 * ge1 + d2 * ge2) * yw * Evar
       + 2 * (t1 * gw1 + t2 * gw2) * yp * Wvar
       + 2 * (t1 * gp1 + t2 * gp2) * yp * Pvar
       + 2 * (t1 * ge1 + t2 * ge2) * yp * Evar
       + (gw1 ^ 2 + gw2 ^ 2) * Wvar ^ 2
       + 2 * (gw1 * gp1 + gw2 * gp2) * Wvar * Pvar
       + 2 * (gw1 * ge1 + gw2 * ge2) * Wvar * Evar
       + (gp1 ^ 2 + gp2 ^ 2) * Pvar ^ 2
       + 2 * (gp1 * ge1 + gp2 * ge2) * Pvar * Evar
       + (ge1 ^ 2 + ge2 ^ 2) * Evar ^ 2)
  ) /\ (
    (
      (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2
    )
    =
    (eta_f ^ 2) *
      (((i_sp - f_sp) ^ 2)
       + 2 * gamma * rho * f_s * (i_sp - f_sp)
       + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))
  ) /\ (
    (
      (eta_w * kc_v * rho * delta) *
      (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
    )
    =
    (eta_w * eta_f) *
      (kc_v * rho * delta * (i_sp - f_sp)
       + gamma * kc_v * (rho ^ 2) * delta * f_s)
  ) /\ (
    (
      ((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) *
      (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
    )
    =
    (
      (eta_pi * eta_f / sig_pi2) *
      (ka_v * rho * delta * R_act * (i_sp - f_sp)
       + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)
    )
  ).
Proof.
  intros d1 d2 t1 t2 gw1 gw2 gp1 gp2 ge1 ge2 yw yp Wvar Pvar Evar
         eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma Hsig.
  split.
  - field; lra.
  - repeat split.
    + ring.
    + ring.
    + field; exact Hsig.
Qed.
