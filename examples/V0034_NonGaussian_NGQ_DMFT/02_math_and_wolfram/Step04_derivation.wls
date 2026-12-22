DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi"];
fstar = dcur/qmu;
C1 = Dhat*wcur/Sqrt[Ndim];
C2 = -gamma*Dhat*wcur/Sqrt[Ndim];
C3 = -(etaw*Ftr*rho*Del*Xhatw)/(Bbatch*Sqrt[Ndim]);
C4 = That*thcurpi/Sqrt[Mdim];
C5 = -That*thcurmu/Sqrt[Mdim];
C6 = -(etapi*fstar*rho*Del*Ract*Xhatpi)/(Bbatch*Sqrt[Mdim]*sigpi^2);
ScompactNG = (1/2)*(
C1*(C1*(1 + x1^2 + d11) + C2*(1 + x1*x2 + d12) + C3*(1 + x1*x3 + d13)) +
C2*(C1*(1 + x2*x1 + d12) + C2*(1 + x2^2 + d22) + C3*(1 + x2*x3 + d23)) +
C3*(C1*(1 + x3*x1 + d13) + C2*(1 + x3*x2 + d23) + C3*(1 + x3^2 + d33)) +
C4*(C4*(1 + x4^2 + d44) + C5*(1 + x4*x5 + d45) + C6*(1 + x4*x6 + d46)) +
C5*(C4*(1 + x5*x4 + d45) + C5*(1 + x5^2 + d55) + C6*(1 + x5*x6 + d56)) +
C6*(C4*(1 + x6*x4 + d46) + C5*(1 + x6*x5 + d56) + C6*(1 + x6^2 + d66))
);
SexplicitNG = (1/2)*(
C1^2 + C1^2*x1^2 + C1^2*d11 +
C2^2 + C2^2*x2^2 + C2^2*d22 +
C3^2 + C3^2*x3^2 + C3^2*d33 +
2*C1*C2 + 2*C1*C2*x1*x2 + 2*C1*C2*d12 +
2*C1*C3 + 2*C1*C3*x1*x3 + 2*C1*C3*d13 +
2*C2*C3 + 2*C2*C3*x2*x3 + 2*C2*C3*d23 +
C4^2 + C4^2*x4^2 + C4^2*d44 +
C5^2 + C5^2*x5^2 + C5^2*d55 +
C6^2 + C6^2*x6^2 + C6^2*d66 +
2*C4*C5 + 2*C4*C5*x4*x5 + 2*C4*C5*d45 +
2*C4*C6 + 2*C4*C6*x4*x6 + 2*C4*C6*d46 +
2*C5*C6 + 2*C5*C6*x5*x6 + 2*C5*C6*d56
);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
