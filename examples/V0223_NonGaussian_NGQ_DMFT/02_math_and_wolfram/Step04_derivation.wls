half = 1/2;
Kss = 1 + xs*xs + 1;
Kcross = 1 + xs*xsp + delssp;
Kspsp = 1 + xsp*xsp + 1;
d = Fcur*Dtrace;
ScompactNG = -half*(Kss*(a + b)*(a + b) + 2*Kcross*(a + b)*c + Kspsp*c*c + Kss*(d + e + f)*(d + e + f));
SexplicitNG = -half*(a*a + a*a*(xs*xs) + a*a + 2*a*b + 2*a*b*(xs*xs) + 2*a*b + b*b + b*b*(xs*xs) + b*b + 2*a*c + 2*a*c*(xs*xsp) + 2*a*c*delssp + 2*b*c + 2*b*c*(xs*xsp) + 2*b*c*delssp + c*c + c*c*(xsp*xsp) + c*c + d*d + d*d*(xs*xs) + d*d + 2*d*e + 2*d*e*(xs*xs) + 2*d*e + 2*d*f + 2*d*f*(xs*xs) + 2*d*f + e*e + e*e*(xs*xs) + e*e + 2*e*f + 2*e*f*(xs*xs) + 2*e*f + f*f + f*f*(xs*xs) + f*f);
AssertZero["ngq_step04_trace_modulated_36terms", Expand[ScompactNG - SexplicitNG]];
