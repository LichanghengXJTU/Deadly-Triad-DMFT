From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0026_step05_grouped_order_parameters :
  forall (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R)
         (Fw Fpi Fmu Feta rW rT rE hw hp hm he xw xp xe : R)
         (kc ka epsf Gw Gpi Geta : R),
    sig_pi2 <> 0 ->
    ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s))^2 =
      (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2))) /\
    ((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
      (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s)) /\
    (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
      (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s)) /\
    (-(1/2)*(hw*Fw + hp*Fpi + hm*Fmu + he*Feta - xw*rW - xp*rT - xe*rE)^2
      = -(1/2)*(Fw^2*hw^2 + Fpi^2*hp^2 + Fmu^2*hm^2 + Feta^2*he^2
              + 2*(Fw*Fpi)*hw*hp + 2*(Fw*Fmu)*hw*hm + 2*(Fw*Feta)*hw*he
              + 2*(Fpi*Fmu)*hp*hm + 2*(Fpi*Feta)*hp*he + 2*(Fmu*Feta)*hm*he)
        + ((Fw*rW)*hw*xw + (Fw*rT)*hw*xp + (Fw*rE)*hw*xe
           + (Fpi*rW)*hp*xw + (Fpi*rT)*hp*xp + (Fpi*rE)*hp*xe
           + (Fmu*rW)*hm*xw + (Fmu*rT)*hm*xp + (Fmu*rE)*hm*xe
           + (Feta*rW)*he*xw + (Feta*rT)*he*xp + (Feta*rE)*he*xe)
        - (1/2)*(rW^2*xw^2 + rT^2*xp^2 + rE^2*xe^2
               + 2*(rW*rT)*xw*xp + 2*(rW*rE)*xw*xe + 2*(rT*rE)*xp*xe)) /\
    (-(1/2)*( (kc*Gw)^2*hw^2 + (ka*Gpi)^2*hp^2 + 0*hm^2 + (epsf*Geta)^2*he^2
            + 2*((kc*Gw)*(ka*Gpi))*hw*hp + 2*((kc*Gw)*0)*hw*hm + 2*((kc*Gw)*(epsf*Geta))*hw*he
            + 2*((ka*Gpi)*0)*hp*hm + 2*((ka*Gpi)*(epsf*Geta))*hp*he + 2*(0*(epsf*Geta))*hm*he)
      = -(1/2)*( (kc^2*Gw^2)*hw^2 + (ka^2*Gpi^2)*hp^2 + 0*hm^2 + (epsf^2*Geta^2)*he^2
              + 2*(kc*ka*Gw*Gpi)*hw*hp + 2*0*hw*hm + 2*(kc*epsf*Gw*Geta)*hw*he
              + 2*0*hp*hm + 2*(ka*epsf*Gpi*Geta)*hp*he + 2*0*hm*he)).
Proof.
  intros eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma
         Fw Fpi Fmu Feta rW rT rE hw hp hm he xw xp xe
         kc ka epsf Gw Gpi Geta Hsig.
  repeat split.
  - ring.
  - ring.
  - field; try assumption; try lra; try ring.
  - field; try lra; try ring.
  - field; try lra; try ring.
Qed.
