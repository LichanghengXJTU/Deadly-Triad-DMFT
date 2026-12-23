a1 = tauhat1*(thetamu1 - thetapi1) + F1*thetahatpi1*rho1*Deltaval1*Ract1;
a2 = tauhat2*(thetamu2 - thetapi2) + F2*thetahatpi2*rho2*Deltaval2*Ract2;
a3 = tauhat3*(thetamu3 - thetapi3) + F3*thetahatpi3*rho3*Deltaval3*Ract3;
a4 = tauhat4*(thetamu4 - thetapi4) + F4*thetahatpi4*rho4*Deltaval4*Ract4;
a5 = tauhat5*(thetamu5 - thetapi5) + F5*thetahatpi5*rho5*Deltaval5*Ract5;
a6 = tauhat6*(thetamu6 - thetapi6) + F6*thetahatpi6*rho6*Deltaval6*Ract6;
ScompactNG = (1/2)*(a1 + a2 + a3 + a4 + a5 + a6)*(a1 + a2 + a3 + a4 + a5 + a6);
SexplicitNG = (1/2)*(a1*a1 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a1*a6 + a2*a1 + a2*a2 + a2*a3 + a2*a4 + a2*a5 + a2*a6 + a3*a1 + a3*a2 + a3*a3 + a3*a4 + a3*a5 + a3*a6 + a4*a1 + a4*a2 + a4*a3 + a4*a4 + a4*a5 + a4*a6 + a5*a1 + a5*a2 + a5*a3 + a5*a4 + a5*a5 + a5*a6 + a6*a1 + a6*a2 + a6*a3 + a6*a4 + a6*a5 + a6*a6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
