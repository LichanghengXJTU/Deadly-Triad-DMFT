a1 = F*rho*Dcur*pihat;
a2 = F*rho*Ract*sigpi;
a3 = F*rho*etahat*eta;
a4 = F*inext*etahat;
a5 = F*gamma*rho*etahat;
a6 = F*etamu*(1 + xs);
ScompactNG = (a1 + a2 + a3 + a4 + a5 + a6)*(a1 + a2 + a3 + a4 + a5 + a6);
SexplicitNG = a1*a1 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a1*a6 + a2*a1 + a2*a2 + a2*a3 + a2*a4 + a2*a5 + a2*a6 + a3*a1 + a3*a2 + a3*a3 + a3*a4 + a3*a5 + a3*a6 + a4*a1 + a4*a2 + a4*a3 + a4*a4 + a4*a5 + a4*a6 + a5*a1 + a5*a2 + a5*a3 + a5*a4 + a5*a5 + a5*a6 + a6*a1 + a6*a2 + a6*a3 + a6*a4 + a6*a5 + a6*a6;
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
