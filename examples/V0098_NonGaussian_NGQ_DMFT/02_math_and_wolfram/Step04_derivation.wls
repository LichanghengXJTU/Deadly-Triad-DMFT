J1 = DeltaHat*w;
J2 = -(etaw/Bbatch)*Ftr*rho*Delta*wHat;
J3 = -gamma*DeltaHat*w;
J4 = TauHat*thpi;
J5 = -TauHat*thmu;
J6 = -(etapi/Bbatch)*rho*Delta*ract*thpiHat/sigpi^2;
ScompactNG = (Kstar/2)*(J1 + J2 + J3 + J4 + J5 + J6)^2;
SexplicitNG = (Kstar/2)*(J1*J1 + J1*J2 + J1*J3 + J1*J4 + J1*J5 + J1*J6 + J2*J1 + J2*J2 + J2*J3 + J2*J4 + J2*J5 + J2*J6 + J3*J1 + J3*J2 + J3*J3 + J3*J4 + J3*J5 + J3*J6 + J4*J1 + J4*J2 + J4*J3 + J4*J4 + J4*J5 + J4*J6 + J5*J1 + J5*J2 + J5*J3 + J5*J4 + J5*J5 + J5*J6 + J6*J1 + J6*J2 + J6*J3 + J6*J4 + J6*J5 + J6*J6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
