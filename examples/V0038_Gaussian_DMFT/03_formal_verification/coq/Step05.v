From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0038_step05_grouped_order_parameters :
  forall (d1 d2 t1 t2 g1 g2 p1 p2 e1 e2 : R)
         (kc ka epsf Gw1 Gw2 Gpi1 Gpi2 Geta1 Geta2 : R)
         (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R),
    sig_pi2 <> 0 ->
    ( (- (1/2)) * ( (d1 + t1 + g1 + p1 + e1)^2
                    + (d2 + t2 + g2 + p2 + e2)^2 )
      = (- (1/2)) * ( (d1^2 + d2^2)
                      + 2*(d1*t1 + d2*t2)
                      + (t1^2 + t2^2)
                      + 2*(g1*d1 + g2*d2)
                      + 2*(p1*d1 + p2*d2)
                      + 2*(e1*d1 + e2*d2)
                      + 2*(g1*t1 + g2*t2)
                      + 2*(p1*t1 + p2*t2)
                      + 2*(e1*t1 + e2*t2)
                      + (g1^2 + g2^2)
                      + (p1^2 + p2^2)
                      + (e1^2 + e2^2)
                      + 2*(g1*p1 + g2*p2)
                      + 2*(g1*e1 + g2*e2)
                      + 2*(p1*e1 + p2*e2) ) )
    /\
    ( ( (kc*Gw1)^2 + (kc*Gw2)^2 )
      + ( (ka*Gpi1)^2 + (ka*Gpi2)^2 )
      + ( (epsf*Geta1)^2 + (epsf*Geta2)^2 )
      + 2*( (kc*Gw1)*(ka*Gpi1) + (kc*Gw2)*(ka*Gpi2) )
      + 2*( (kc*Gw1)*(epsf*Geta1) + (kc*Gw2)*(epsf*Geta2) )
      + 2*( (ka*Gpi1)*(epsf*Geta1) + (ka*Gpi2)*(epsf*Geta2) )
      = kc^2 * (Gw1^2 + Gw2^2)
        + ka^2 * (Gpi1^2 + Gpi2^2)
        + epsf^2 * (Geta1^2 + Geta2^2)
        + 2*kc*ka*(Gw1*Gpi1 + Gw2*Gpi2)
        + 2*kc*epsf*(Gw1*Geta1 + Gw2*Geta2)
        + 2*ka*epsf*(Gpi1*Geta1 + Gpi2*Geta2) )
    /\
    ( ( eta_f * ((i_sp - f_sp) + gamma*rho*f_s) )^2
      = eta_f^2 * ( (i_sp - f_sp)^2
                    + 2*gamma*rho*f_s*(i_sp - f_sp)
                    + gamma^2*rho^2*f_s^2 ) )
    /\
    ( ( eta_w*kc_v*rho*delta ) * ( eta_f * ((i_sp - f_sp) + gamma*rho*f_s) )
      = ( eta_w*eta_f ) *
        ( kc_v*rho*delta*(i_sp - f_sp)
          + gamma*kc_v*(rho^2)*delta*f_s ) )
    /\
    ( ( (eta_pi/sig_pi2)*ka_v*rho*delta*R_act )
      * ( eta_f * ((i_sp - f_sp) + gamma*rho*f_s) )
      = ( eta_pi*eta_f/sig_pi2 ) *
        ( ka_v*rho*delta*R_act*(i_sp - f_sp)
          + gamma*ka_v*(rho^2)*delta*R_act*f_s ) ).
Proof.
  intros d1 d2 t1 t2 g1 g2 p1 p2 e1 e2
         kc ka epsf Gw1 Gw2 Gpi1 Gpi2 Geta1 Geta2
         eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma
         Hs.
  repeat split.
  - field; lra.
  - ring.
  - ring.
  - ring.
  - field; try lra; try ring; exact Hs.
Qed.
